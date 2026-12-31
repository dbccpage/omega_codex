import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.HomomorphismsFromLimitFields
noncomputable section
namespace ArtinAllFields.StageFunctoriality
open ArtinSoluble Function Filter
variable {p j : ℕ} [Fact p.Prime] {L : LimitField p} {G : ℕ → Subgroup GQ} {u : ℕ → QPlace} {A : Type} [CommGroup A] [Finite A] {f : ℕ → GQ → A}
  (hG : Z.IsFieldSeq L.toSubgroup G) (t : ∀ a : A, a ^ p ^ j = 1)
  (hf : ∀ᶠ m in NatHyperfilter, IsLocallyConstant (f m) ∧ ∀ a ∈ (u m).D ⊓ G m, ∀ b ∈ (u m).D ⊓ G m, f m (a * b) = f m a * f m b)
include hG t hf

theorem exists_kill : ∃ V : GaloisSeq p, V.field ≤ L ∧ ∀ᶠ m in NatHyperfilter, ∀ a ∈ (u m).D, a ∈ V.U m → f m a = 1 := by
  obtain ⟨V₀, l₀⟩ := PoitouTate₃.exists_on_le L
  obtain ⟨N, l₁, N', l₂, h⟩ := frequently_atBot.1 (PoitouTate₃.bdd_local ⊤ (.ofSeq p u) (Additive A) ⟨j, t⟩) V₀.on
  obtain ⟨V, l₃⟩ := PoitouTate₃.exists_on_le N'.toOpenSubgroup
  refine ⟨V, fun _ h => l₀ (l₁ (l₂ (l₃ h))), by_contra fun n => ?_⟩
  have c : ∀ᶠ m in NatHyperfilter, Quot.out (Place.ofSeq p u).char m = (u m).char := Germ.coe_eq.1 ((Quot.out_eq _).trans (Place.char_ofSeq u))
  obtain ⟨i, h, e₀, e, c', n, c, hf, le⟩ := (h.and <| (PoitouTate₃.ev_fld_field V₀).and <| (PoitouTate₃.ev_fld_field V).and <| (PoitouTate₃.eventually_char_pl_eq (.ofSeq p u)).and <|
    PoitouTate₃.eventually_AF_snd <| (Ultrafilter.eventually_not.2 n).and <| c.and <| hf.and <| hG.le V₀.ofSeq_mem_field l₀).exists
  obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (c'.trans c).symm
  simp only [← hg, OpenSubgroup.toSubgroup_top, PoitouTate₃.fld_top, inf_top_eq] at h
  have k (a) (m : a ∈ (g • u i.2).D ⊓ PoitouTate₃.fld N.toSubgroup i) : g⁻¹ * a * g ∈ (u i.2).D ⊓ G i.2 :=
    ⟨QPlace.mem_D_smul.1 m.1, le ((V₀.normal _).conj_mem' _ (e₀.le (PoitouTate₃.fld_mono l₁ i m.2)) g)⟩
  refine n fun a d m => ?_
  have m := PoitouTate₃.fld_mono (L := N'.toSubgroup) l₃ i (e.ge ((V.normal _).conj_mem _ m g))
  simpa [mul_assoc] using h (fun a => .ofMul (f i.2 (g⁻¹ * a * g))) (PoitouTate₃.isContinuousCochain1_of_isLocallyConstant (hf.1.comp_continuous (f := (g⁻¹ * · * g)) (by fun_prop)))
    (fun a ha b hb => by rw [← ofMul_mul, ← hf.2 _ (k a ha) _ (k b hb)]; simp [mul_assoc]) (by simp) (g * a * g⁻¹)
    ⟨QPlace.mem_D_smul.2 (by simpa [mul_assoc]), PoitouTate₃.fld_mono l₂ i m⟩ m

theorem eq_one_of_cl {s} (hs : s ∈ aeSub fun m => (u m).D ⊓ G m) (h : cl ((Place.ofSeq p u).D ⊓ L.toSubgroup) .univ (ofSeq p s) = 1) :
    ∀ᶠ m in NatHyperfilter, f m (s m) = 1 := by
  obtain ⟨V, l, k⟩ := exists_kill hG t hf
  let D := (Place.ofSeq p u).D ⊓ L.toSubgroup
  let X := aeSub fun m => (u m).D ⊓ G m
  let π : X →* 𝔾 p ⧸ V.field.toSubgroup := (QuotientGroup.mk' _).comp ((ofSeq p).comp X.subtype)
  let θ : X →* Germ (NatHyperfilter : Filter ℕ) A := .mk' (fun s => ↑fun m => f m (s.1 m)) fun a b => Germ.coe_eq.2 (by
    filter_upwards [mem_aeSub.1 a.2, mem_aeSub.1 b.2, hf] with m a b h using h.2 _ a _ b)
  obtain ⟨ψ, e⟩ : ∃ ψ : _ → _, ∀ x, ψ (π x) = θ x := ⟨_, FactorsThrough.extend_apply (f := π) (g := θ) (fun a b e => θ.eq_iff.2 <| Germ.coe_eq.2 (by
    filter_upwards [mem_aeSub.1 (b⁻¹ * a).2, (V.ofSeq_mem_field (b⁻¹ * a).1).1 ((QuotientGroup.eq_one_iff _).1 (π.eq_iff.1 e)), k] with m a b k using k _ a.1 b)) 1⟩
  have sj (d : D) : ∃ x, (d.1 : _ ⧸ _) = π x := by
    obtain ⟨x, a, b⟩ := exists_ofSeq_of_mem_limSub ((Place.D_ofSeq u).le d.2.1) V.field
    exact ⟨⟨x, ((hG x).1 ((Cheb.mem_iff_of_near (l b)).1 d.2.2)).mono fun m h => ⟨a m, h⟩⟩, QuotientGroup.eq.2 b⟩
  choose r hr using sj
  let Ψ : D →* Germ (NatHyperfilter : Filter ℕ) A := .mk' (fun d => ψ d.1) fun a b => by
    rw [Subgroup.coe_mul, QuotientGroup.mk_mul, hr, hr, ← π.map_mul, e, e, e, θ.map_mul]
  have : clKer D .univ ≤ Ψ.ker := sInf_le ⟨((IsLocallyConstant.of_discrete ψ).comp_continuous (QuotientGroup.continuous_mk.comp continuous_subtype_val)).isOpen_fiber 1,
    Abelianization.commutator_subset_ker Ψ, ⟨j, fun d => (Ψ.map_pow _ _).trans (by
      show ψ d.1 ^ _ = 1
      rw [hr, e]; exact Germ.coe_eq.2 (.of_forall fun _ => t _))⟩, by simp⟩
  have m : ofSeq p s ∈ D := ⟨Z.ofSeq_mem_D ((mem_aeSub.1 hs).mono fun _ h => h.1), (hG s).2 ((mem_aeSub.1 hs).mono fun _ h => h.2)⟩
  rw [cl_of_mem m] at h
  exact Germ.coe_eq.1 ((e ⟨s, hs⟩).symm.trans (this ((QuotientGroup.eq_one_iff (⟨_, m⟩ : D)).1 h)))

end ArtinAllFields.StageFunctoriality
