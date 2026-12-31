import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.GlobalExtension
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Krasner
noncomputable section
namespace ArtinAllFieldsProofs.SimultaneousPreimages
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_open_le (N : ℕ) : ∃ M : Subgroup (PadicAbsoluteGaloisGroup₂ p), IsOpen (M : Set (PadicAbsoluteGaloisGroup₂ p)) ∧
    ∀ U : Subgroup (PadicAbsoluteGaloisGroup₂ p), IsOpen (U : Set (PadicAbsoluteGaloisGroup₂ p)) → U.index ≤ N → M ≤ U := open ComplementsTheory in by
  have j := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨P, hP, -, ind⟩ := (PadicHodge.trans p).ind j
  obtain ⟨L, hL, H⟩ := LocalCyclicSolvable.locFin_holds ⊥ P N.factorial hP
  refine ⟨PadicHodge.localGaloisComap j L P, ((PadicHodge.trans p).op P j L ind hL).1, fun U hU hi g hg => ?_⟩
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set F := MulAction.toPermHom (PadicAbsoluteGaloisGroup₂ p) (PadicAbsoluteGaloisGroup₂ p ⧸ U) with hF
  have ho : IsOpen (U.normalCore : Set (PadicAbsoluteGaloisGroup₂ p)) := by
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
    have hc := U.isClosed_of_isOpen hU
    show IsClosed {a : PadicAbsoluteGaloisGroup₂ p | ∀ b : PadicAbsoluteGaloisGroup₂ p, b * a * b⁻¹ ∈ U}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b => hc.preimage (f := fun a : PadicAbsoluteGaloisGroup₂ p => b * a * b⁻¹) (by fun_prop)
  obtain ⟨k, -, hk, le⟩ := ((PadicHodge.trans p).op P j ⊥ ind inferInstance).2.2 _ ho
  have er : ∀ x, x ∈ (PadicHodge.res j).range ↔ x ∈ CharactersWithLocalConditions.Dec P := fun x => SetLike.ext_iff.1 ((PadicHodge.trans p).range P j ind) x
  have eg : PadicHodge.localGaloisComap j L P = Subgroup.comap (PadicHodge.res j) (CharactersWithLocalConditions.Gal L) := ((PadicHodge.trans p).op P j L ind hL).2.1
  have ek : PadicHodge.localGaloisComap j k P = Subgroup.comap (PadicHodge.res j) (CharactersWithLocalConditions.Gal k) := ((PadicHodge.trans p).op P j k ind hk).2.1
  have inj := ((PadicHodge.trans p).inj j).1
  let f : CharactersWithLocalConditions.G → Equiv.Perm (PadicAbsoluteGaloisGroup₂ p ⧸ U) := Function.extend (PadicHodge.res j) F (fun _ => 1)
  have hf : ∀ s, f (PadicHodge.res j s) = F s := fun s => inj.extend_apply F _ s
  have hc : Nat.card (Equiv.Perm (PadicAbsoluteGaloisGroup₂ p ⧸ U)) ≤ N.factorial := by
    rw [Nat.card_perm]; exact Nat.factorial_le hi
  have key := H _ f hc ?_ ⟨k, hk, fun x hx hx' => ?_⟩ (PadicHodge.res j g) ?_
  · rw [hf] at key
    have : g ∈ U.normalCore := by rw [Subgroup.normalCore_eq_ker]; exact key
    exact U.normalCore_le this
  · intro a ha b hb
    obtain ⟨s, rfl⟩ := (er a).2 ha.1
    obtain ⟨t, rfl⟩ := (er b).2 hb.1
    rw [← map_mul, hf, hf, hf, map_mul]
  · obtain ⟨s, rfl⟩ := (er x).2 hx.1
    rw [hf]
    have : s ∈ U.normalCore := le (ek.ge hx')
    rw [Subgroup.normalCore_eq_ker] at this
    exact this
  · exact ⟨⟨(er _).1 ⟨g, rfl⟩, FrobeniusInertiaGalois₂.Gal_bot _⟩, eg.le hg⟩

theorem exists_gens (H : Subgroup (PadicAbsoluteGaloisGroup₂ p)) (hH : IsOpen (H : Set (PadicAbsoluteGaloisGroup₂ p))) : ∃ Γ : Finset H,
    ∀ (Q : Type) [Monoid Q] [Finite Q] (f : H →* Q), IsOpen {x : H | f x = 1} →
      (∀ x, ∃ e : ℕ, f x ^ p ^ e = 1) → ∀ T : Submonoid Q, (∀ γ ∈ Γ, f γ ∈ T) → ∀ x, f x ∈ T := by
  classical
  obtain ⟨M, hM, le⟩ := exists_open_le (p := p) (p * H.index)
  have hM' : IsOpen (M.subgroupOf H : Set H) := hM.preimage continuous_subtype_val
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have : Finite (H ⧸ M.subgroupOf H) := Subgroup.quotient_finite_of_isOpen _ hM'
  cases nonempty_fintype (H ⧸ M.subgroupOf H)
  refine ⟨Finset.univ.image (Quotient.out : H ⧸ M.subgroupOf H → H), fun Q _ _ f ho hp' T hT x => ?_⟩
  let S : Subgroup H := { T.comap f with
    inv_mem' := fun {a} (ha : f a ∈ T) => by
      obtain ⟨e, he⟩ := hp' a
      have hm : a ^ (p ^ e - 1) * a = a ^ p ^ e := pow_sub_one_mul (pow_pos hp.out.pos e).ne' a
      have : f a⁻¹ = f a ^ (p ^ e - 1) := by
        calc f a⁻¹ = f (a ^ (p ^ e - 1) * a) * f a⁻¹ := by rw [hm, map_pow, he, one_mul]
          _ = f a ^ (p ^ e - 1) := by rw [← map_mul, mul_inv_cancel_right, map_pow]
      show f a⁻¹ ∈ T
      exact this ▸ pow_mem ha _ }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top x : x ∈ S)
  by_contra ne
  let F : H →* Qˣ := f.toHomUnits
  have hker : ∀ a, a ∈ F.ker ↔ f a = 1 := fun a => Units.ext_iff
  have le' : F.ker ≤ S := fun a ha => (show f a ∈ T by rw [(hker a).1 ha]; exact one_mem T)
  have : Finite (H ⧸ F.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective F)
  have pg : IsPGroup p (H ⧸ F.ker) := fun a => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨e, he⟩ := hp' b
    exact ⟨e, (QuotientGroup.eq_one_iff (b ^ p ^ e)).2 ((hker _).2 (by rw [map_pow, he]))⟩
  obtain ⟨n, hn⟩ := pg.exists_card_eq
  let S' := S.map (QuotientGroup.mk' F.ker)
  have pS : IsPGroup p S' := pg.to_subgroup S'
  obtain ⟨m, hm⟩ := pS.exists_card_eq
  have hmn : m < n := by
    refine (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 (hm ▸ hn ▸ lt_of_le_of_ne S'.card_le_card_group fun e => ne ?_)
    have hS' : S' = ⊤ := Subgroup.eq_top_of_card_eq _ e
    rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' F.ker) (H := S) (by rwa [QuotientGroup.ker_mk']),
      show S.map _ = ⊤ from hS', Subgroup.comap_top]
  obtain ⟨K, hK, hSK⟩ := Sylow.exists_subgroup_card_pow_prime_le p (m := n - 1) (by rw [hn]; exact pow_dvd_pow p (Nat.sub_le _ _)) S' hm (by omega)
  have hKi : K.index = p := by
    have := K.card_mul_index
    rw [hK, hn, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) this
  let U₀ : Subgroup H := K.comap (QuotientGroup.mk' F.ker)
  have hS0 : S ≤ U₀ := fun a ha => hSK ⟨a, ha, rfl⟩
  have hU₀ : U₀.index = p := by
    rw [Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective _), hKi]
  have hkero : IsOpen (F.ker : Set H) := by
    convert ho using 1; ext a; exact hker a
  have hUo : IsOpen ((U₀.map H.subtype : Subgroup (PadicAbsoluteGaloisGroup₂ p)) : Set (PadicAbsoluteGaloisGroup₂ p)) :=
    have : IsOpen (U₀ : Set H) := Subgroup.isOpen_mono (le'.trans hS0) hkero
    hH.isOpenMap_subtype_val _ this
  have hM0 : M ≤ U₀.map H.subtype := le _ hUo (by rw [Subgroup.index_map_subtype, hU₀])
  refine absurd hU₀ ?_
  have : U₀ = ⊤ := Subgroup.eq_top_iff' _ |>.2 fun a => by
    have h1 : Quotient.out (a : H ⧸ M.subgroupOf H) ∈ U₀ := hS0 (hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have h2 := (QuotientGroup.eq (s := M.subgroupOf H)).1 (QuotientGroup.out_eq' (a : H ⧸ M.subgroupOf H))
    obtain ⟨b, hb, e⟩ := hM0 h2
    have : (Quotient.out (a : H ⧸ M.subgroupOf H))⁻¹ * a ∈ U₀ := (H.subtype_injective e) ▸ hb
    simpa using mul_mem h1 this
  rw [this, Subgroup.index_top]
  exact hp.out.one_lt.ne

end ArtinAllFieldsProofs.SimultaneousPreimages
end
