import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Induction.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
noncomputable section
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTower
open ArtinSoluble ArtinSoluble.DiscreteCohomology Function
open BaseChange₃.UnitsAndCharacters (tr)
open EveryFieldAutomorphy (Step Steps above)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T Z : K.Lev} {A B : Finset ℕ} {ψ ψ₀ : K.G → ZMod p} {w : Place p} {k keep : 𝔾 p}
  {N : Set (Place p)} {Φ : Fld E → Prop} {D : ℕ}

variable (K) in
theorem exists_lev (A : Finset ℕ) : ∃ S : K.Lev, InducedClasses.Fix S ∧ above p A ⊆ S.set := by
  refine ⟨⟨pPlaces p ∪ above p A, (isLevel_pPlaces _).union ⟨fun g _ w ⟨l, a, b⟩ => ⟨l, a, by simpa using b⟩,
    (A.finite_toSet.image Filter.Germ.const).subset ?_⟩⟩, ?_, Set.subset_union_right⟩
  · rintro _ ⟨w, ⟨l, a, b⟩, rfl⟩; exact ⟨l, a, b.symm⟩
  · rintro w (h | ⟨l, -, h⟩); exacts [⟨p, h⟩, ⟨l, h⟩]

def Deg (w : Place p) (k : 𝔾 p) (D : ℕ) : Prop := ∃ φ, w.IsFrobQ φ ∧ (φ ^ D)⁻¹ * k ∈ w.I

structure Inert (S : K.Lev) (ψ : K.G → ZMod p) : Prop where
  wild : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → ψ g = 0
  unr : ∀ w ∈ S, ∀ g : K.G, ↑g ∈ w.I → ψ g = 0
  frob : ∀ w ∈ tames S, ∀ g : K.G, w.IsFrob K.G g → ψ g = 1

open Place.Aux in
theorem Inert.val (i : Inert S ψ) (m : ψ ∈ Z.homs (ZMod p)) (hw : w ∈ tames S) (dg : Deg w k D) (hk : k ∈ K.G) :
    ∃ d : ℕ, D = w.resDeg K.G * d ∧ ψ ⟨k, hk⟩ = d := by
  obtain ⟨b, hb, e⟩ := dg
  obtain ⟨d, rfl⟩ := (resDeg_dvd_iff hb K.K D).2 ⟨k, hk, e⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K.K
  lift φ to K.G using hφ.mem
  obtain ⟨a, ha, e'⟩ := frob_pow hφ d
  refine ⟨d, rfl, ?_⟩
  rw [← mul_inv_cancel_left (φ ^ d) ⟨k, hk⟩, m.1, InducedClasses.homs_pow m, i.frob w hw φ hφ, i.unr w hw.1 ((φ ^ d)⁻¹ * ⟨k, hk⟩)
    (Place.Aux.tr (sy e') (Place.Aux.tr (Place.Aux.pow_congr (frob_mem ha) ((frob_iff ha).1 hb) _) e)), mul_one, add_zero]

variable (hK : IsFixedField K.G)
include hK

theorem exists_step (hS : InducedClasses.Fix S) (m : ψ ∈ S.homs (ZMod p)) (sp : ∀ w ∈ above p A, ∀ g : K.G, ↑g ∈ w.D → ψ g = 0) (hw : w ∉ above p B) {g : K.G}
    (hg : ↑g ∈ w.I) (ne : ψ g ≠ 0) : ∃ F, IsInGaloisPExtension K F ∧ (∀ g : K.G, ↑g ∈ F.G ↔ ψ g = 0) ∧ Step A B K.K F.K := by
  obtain ⟨F, le, fx, ker⟩ := CentralEmbeddingProblem.exists_ker hK hS (CentralEmbeddingProblem.toHom m) (CentralEmbeddingProblem.homs_const m) fun _ => CentralEmbeddingProblem.homs_unr m
  have k (g : K.G) : ↑g ∈ F.G ↔ ψ g = 0 := ker g
  refine ⟨F, ⟨le, fx, 1, fun g hg => (k (⟨g, hg⟩ ^ p ^ 1)).2 (by rw [InducedClasses.homs_pow m]; simp)⟩, k,
    ⟨le, fun a ha x hx => (k (⟨a, ha⟩ * ⟨x, le hx⟩ * ⟨a, ha⟩⁻¹)).2 ((CentralEmbeddingProblem.homs_conj m _ _).trans ((k _).1 hx))⟩, ?_,
    fun w hw g hg => (k ⟨g, hg.2⟩).2 (sp w hw _ hg.1), w, hw, hS w (by_contra fun h => ne (InducedClasses.homs_unr m h hg)), fun u => ne ((k g).1 (u ⟨hg, g.2⟩))⟩
  show (F.G.subgroupOf K.G).index.Prime
  rw [show F.G.subgroupOf K.G = (CentralEmbeddingProblem.toHom m).ker from Subgroup.ext ker, Subgroup.index_ker, (CentralEmbeddingProblem.toHom m).range_eq_top.2 (InducedClasses.homs_surj m ne)]
  simpa using hp.1

theorem exists_inert (hS : InducedClasses.Fix S) : ∃ V, Mod S V ∧ ∃ ψ ∈ V.homs (ZMod p), Inert S ψ ∧ ∃ g ∈ inertiaOff K.G S.set, ψ g = 1 := by
  have L (w : Place p) : ∃ f ∈ Z1 (tr K p) w.D, (w ∈ pPlaces p → f = 0) ∧ (∀ g : K.G, ↑g ∈ w.I → f g = 0) ∧
      (w ∉ pPlaces p → ∀ g : K.G, w.IsFrob K.G g → f g = 1) := by
    by_cases h : w ∈ pPlaces p; · exact ⟨0, zero_mem _, by simp [h]⟩
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K.K
    lift φ to K.G using hφ.mem
    obtain ⟨u, u1, u2, u3⟩ := BaseChange₃.UnitsAndCharacters.exists_unr p hφ
    refine ⟨u, u1, (absurd · h), u2, fun _ g hg => ?_⟩
    have i : (φ⁻¹ * g).1 ∈ w.I := (hφ.isFrob_iff.1 hg).1
    simpa [u3, u2 _ i] using u1.2 φ (φ⁻¹ * g) hφ.mem_D (w.I_le_D i)
  choose f hf f0 f1 f2 using L
  obtain ⟨V, hV, ψ, m, loc, new⟩ := CentralEmbeddingProblem.wang_new hK hS dvd_rfl fun v => hf v.1.place
  have H (w) (hw : w ∈ S) : ∃ c : K.G, ∀ g : K.G, ↑g ∈ w.D → ψ g = f (c.1 • w) (c * g * c⁻¹) := by
    obtain ⟨v, c, e⟩ := CentralEmbeddingProblem.exists_prime hw
    exact ⟨c, fun g hg => by rw [e, ← loc v _ (by simpa [← e]), CentralEmbeddingProblem.homs_conj m]⟩
  choose c H using H
  refine ⟨V, hV, ψ, m, ⟨fun w hw g hg => ?_, fun w hw g hg => ?_, fun w hw g hg => ?_⟩, new⟩
  · rw [H w (S.isLevel.2 hw) g hg, f0 _ (by simpa)]; rfl
  · rw [H w hw g (w.I_le_D hg), f1 _ _ (by simpa)]
  · exact (H w hw.1 g hg.mem_D).trans (f2 _ (by simpa using hw.2) _ (hg.smul (c w hw.1).2))

variable (B) in
theorem exists_meets (hZ : Mod T Z) (m : ψ₀ ∈ Z.homs (ZMod p)) (dj : ∀ w ∈ above p A, w ∉ T) : ∃ F ψ, Meets T Z ψ₀ F ψ ∧ Step A B K.K F.K := by
  obtain ⟨S, hS, le, sub⟩ : ∃ S : K.Lev, InducedClasses.Fix S ∧ Z ≤ S ∧ above p (A ∪ B) ⊆ S.set :=
    let ⟨S, a, b⟩ := exists_lev K (A ∪ B); ⟨S ⊔ Z, InducedClasses.fix_sup a hZ.fixed, le_sup_right, fun _ h => .inl (b h)⟩
  have L (w : Place p) : ∃ f ∈ Z1 (tr K p) w.D, (w ∉ pPlaces p → f = 0) ∧ (w ∈ pPlaces p → ∀ g : K.G, ↑g ∈ w.D → f g = ψ₀ g) := by
    by_cases h : w ∈ pPlaces p; swap; · exact ⟨0, zero_mem _, by simp [h]⟩
    obtain ⟨u, s, e⟩ := CentralEmbeddingProblem.exists_ext (F := K) (w := w) ((CentralEmbeddingProblem.homs_const m).comp_continuous continuous_subtype_val)
    replace e (g : K.G) (hg : ↑g ∈ w.D) : u g = ψ₀ g := e ⟨g, hg⟩
    exact ⟨u, ⟨s, fun a b x y => by rw [e a x, e b y, e (a * b) (w.D.mul_mem x y)]; exact m.1 a b⟩, (absurd h ·), fun _ => e⟩
  choose f hf f0 f1 using L
  obtain ⟨U, hU, χ, hχ, loc⟩ := CentralEmbeddingProblem.wang hK hS fun v => hf v.1.place
  have H (w) (hw : w ∈ S) (g : K.G) (hg : ↑g ∈ w.D) : (w ∉ pPlaces p → χ g = 0) ∧ (w ∈ pPlaces p → χ g = ψ₀ g) := by
    obtain ⟨v, c, e⟩ := CentralEmbeddingProblem.exists_prime hw
    rw [← CentralEmbeddingProblem.homs_conj hχ c, loc v _ (by simpa [← e]), ← e]
    exact ⟨fun h => by rw [f0 _ (by simpa)]; rfl, fun h => by rw [f1 _ (by simpa) _ (by simpa), CentralEmbeddingProblem.homs_conj m]⟩
  obtain ⟨V, hV, η, hη, ram, z, g, ⟨u, hu, hg⟩, ne⟩ := CentralEmbeddingProblem.exists_class hK hU.fixed (N := tames T)
    (fun s hs w h => ⟨T.isLevel.stable s hs w h.1, by simpa using h.2⟩) fun w h => hU.le (le (hZ.le h.1))
  have mem := add_mem hη (U.homs_mono hV.le hχ)
  replace ne : (η + χ) g ≠ 0 := by simpa [InducedClasses.homs_unr hχ hu hg]
  obtain ⟨F, l, ker, s⟩ := exists_step (A := A) (B := B) hK hV.fixed mem (fun w hw g hg => by
    have s : w ∈ S := sub (hw.imp fun _ h => ⟨Finset.mem_union_left _ h.1, h.2⟩)
    simp [(H w s g hg).1 fun h => dj w hw (T.isLevel.2 h), z w ⟨hU.le s, fun h => dj w hw h.1⟩ g hg])
    (fun h => hu (hU.le (sub (h.imp fun _ h => ⟨Finset.mem_union_right _ h.1, h.2⟩)))) hg ne
  refine ⟨F, _, ⟨l.le, ker, ⟨V, ⟨le.trans (hU.le.trans hV.le), hV.fixed⟩, mem⟩, fun w hw g hg => ?_, fun w hw => (ram w hw).imp fun g h => ⟨h.1, ?_⟩,
    g, ⟨u, fun h => hu (hU.le (le h)), hg⟩, ne⟩, s⟩
  · simp [(H w (S.isLevel.2 hw) g hg).2 hw, z w ⟨U.isLevel.2 hw, fun h => h.2 hw⟩ g hg]
  · simpa [(H w (le (hZ.le hw.1)) g (w.I_le_D h.1)).1 hw.2] using h.2

omit hK hp in
theorem not_above : w ∉ above p ∅ := fun ⟨_, h, _⟩ => Finset.notMem_empty _ h

theorem exists_meets_tame (hZ : Mod T Z) (m : ψ₀ ∈ Z.homs (ZMod p)) (fx : w.IsFixed) (hw : w ∉ pPlaces p) (dg : Deg w k D) (hk : k ∈ K.G)
    (nd : ¬ w.resDeg K.G * p ∣ D) : ∃ F ψ, Meets T Z ψ₀ F ψ ∧ Step ∅ ∅ K.K F.K ∧ k ∈ F.G := by
  obtain ⟨_, ψ, ⟨-, -, ⟨U, hU, hψ⟩, wild, ram, g, ⟨v, hv, hg⟩, ne⟩, -⟩ := exists_meets (A := ∅) ∅ hK hZ m fun _ h => (not_above h).elim
  obtain ⟨l, hl⟩ := fx
  obtain ⟨S, hS, sub⟩ := exists_lev K {l}
  obtain ⟨V, hV, u, hu, i, -⟩ := exists_inert hK (InducedClasses.fix_sup hS hU.fixed)
  obtain ⟨d, rfl, e⟩ := i.val hu ⟨.inl (sub ⟨l, by simp, hl⟩), hw⟩ dg hk
  have d0 : (d : ZMod p) ≠ 0 := fun h => nd (mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have le := le_sup_right.trans hV.le
  have mem := sub_mem (U.homs_mono le hψ) (Submodule.smul_mem _ (ψ ⟨k, hk⟩ / d) hu)
  have R {v : Place p} {g : K.G} (hg : ↑g ∈ v.I) (ne : ψ g ≠ 0) : (ψ - (ψ ⟨k, hk⟩ / d) • u) g ≠ 0 := by
    simpa [i.unr v (.inr (by_contra fun h => ne (InducedClasses.homs_unr hψ h hg))) g hg]
  obtain ⟨F, l, ker, s⟩ := exists_step (A := ∅) hK hV.fixed mem (fun _ h => (not_above h).elim) not_above hg (R hg ne)
  exact ⟨F, _, ⟨l.le, ker, ⟨V, ⟨hU.le.trans le, hV.fixed⟩, mem⟩, fun w hw g hg => by simp [i.wild w hw g hg, wild w hw g hg],
    fun w hw => (ram w hw).imp fun g h => ⟨h.1, R h.1 h.2⟩, g, ⟨v, hv, hg⟩, R hg ne⟩, s, (ker ⟨k, hk⟩).2 (by simp [e, d0])⟩

variable (B) in
theorem follow (h : Purges k N Φ K) (dj : ∀ w ∈ above p A, w ∉ N ∧ w ∉ pPlaces p) (hw : w ∈ pPlaces p) (hD : k ∈ w.D) (hk : k ∈ K.G) :
    ∃ F ≤ K, Steps A B K.K F.K ∧ k ∈ F.G ∧ Φ F := by
  induction h with
  | done h => exact ⟨_, le_rfl, .refl, hk, h⟩
  | step T Z ψ₀ hZ hN m z _ ih =>
    obtain ⟨F, ψ, h, s⟩ := exists_meets (A := A) B hK hZ m fun w a b => (dj w a).1 (hN ⟨b, (dj w a).2⟩)
    obtain ⟨L, l, t, r⟩ := ih F ψ h (h.pExt hK).fixed ((h.ker ⟨k, hk⟩).2 ((h.wild w hw _ hD).trans (z hk)))
    exact ⟨L, l.trans h.le, .head s t, r⟩

theorem follow_tame (h : Purges keep N Φ K) (fx : w.IsFixed) (hw : w ∉ pPlaces p) (dg : Deg w k D) (hk : k ∈ K.G) (nd : ¬ w.resDeg K.G * p ∣ D) :
    ∃ F ≤ K, Steps ∅ ∅ K.K F.K ∧ k ∈ F.G ∧ Φ F := by
  induction h with
  | done h => exact ⟨_, le_rfl, .refl, hk, h⟩
  | step T Z ψ₀ hZ _ m _ _ ih =>
    obtain ⟨F, ψ, h, s, hk⟩ := exists_meets_tame hK hZ m fx hw dg hk nd
    obtain ⟨L, l, t, r⟩ := ih F ψ h (h.pExt hK).fixed hk fun d => nd ((mul_dvd_mul_right (w.resDeg_dvd h.le) p).trans d)
    exact ⟨L, l.trans h.le, .head s t, r⟩

omit hK
open IsLocalRing
variable {n : ℕ} {O : Type} [CommRing O] [CA.IsCNL O] [Algebra ℤ_[p] O] {P : Rep p n O} {Q : K.Lev}

theorem thin (h : IsTuple Q P) : Thin P (maximalIdeal O) K := fun w hw => let ⟨g, a, b⟩ := h.f1 w hw; ⟨g, a, b, h.x_mem g g.2⟩

theorem purges (h : IsTuple Q P) (hw : w ∈ pPlaces p) (hD : k ∈ w.D) (hk : k ∈ K.G) (hS : InducedClasses.Fix S) : Purges k (Q.set ∪ S.setᶜ) (Reached P (maximalIdeal O)) K :=
  (h.purges_clean (pow_one _).le (thin h) ⟨w, hw, hD⟩ (h.x_mem k hk)).bind h.field Set.subset_union_left fun _ l ⟨_, c⟩ =>
    ((h.clean l.le c).purges_reached (pow_one _).le (maximalIdeal.isMaximal O).ne_top c k (S := S.above l.le) hS).bind c.fixed
      Set.subset_union_right fun _ _ => .done

variable (B) in
theorem reach_split (h : IsTuple Q P) (dj : ∀ w ∈ above p A, w ∉ Q) : ∃ F ≤ K, Relation.TransGen (Step A B) K.K F.K ∧ Reached P (maximalIdeal O) F := by
  obtain ⟨F, ψ, m, s⟩ := exists_meets B h.field ⟨le_rfl, h.fixed⟩ (zero_mem _) dj
  have h' := (h.split (thin h) (m.pExt h.field) fun w hw g hg => (m.ker ⟨g, hg.2⟩).2 (m.wild w hw _ hg.1)).1
  obtain ⟨S, hS, sub⟩ := exists_lev F A
  obtain ⟨L, l, t, -, r⟩ := follow (A := A) B h'.field (purges h' E.v_mem (one_mem _) (one_mem _) hS)
    (fun w a => ⟨fun b => b.elim (dj w a) (· (sub a)), fun b => dj w a (Q.isLevel.2 b)⟩) E.v_mem (one_mem _) (one_mem _)
  exact ⟨L, l.trans m.le, .head' s t, r⟩

theorem reach_keep (h : IsTuple Q P) (fx : w.IsFixed) (dg : Deg w k D) (pos : 0 < D) (hk : k ∈ K.G) :
    ∃ F ≤ K, Steps ∅ ∅ K.K F.K ∧ k ∈ F.G ∧ Reached P (maximalIdeal O) F := by
  by_cases hw : w ∈ pPlaces p
  · obtain ⟨φ, a, b⟩ := dg
    have hD := Place.Aux.mem (pow_mem (Place.Aux.frob_mem a) D) (w.I_le_D b)
    exact follow ∅ h.field (purges h hw hD hk h.fixed) (fun _ h => (not_above h).elim) hw hD hk
  induction e : D + 1 - w.resDeg K.G using Nat.strong_induction_on generalizing K with | _ j ih
  by_cases nd : w.resDeg K.G * p ∣ D; swap
  · exact follow_tame h.field (purges h E.v_mem (one_mem _) (one_mem _) h.fixed) fx hw dg hk nd
  obtain ⟨l, hl⟩ := fx
  obtain ⟨S, hS, sub⟩ := exists_lev K {l}
  have tw : w ∈ tames S := ⟨sub ⟨l, by simp, hl⟩, hw⟩
  obtain ⟨V, hV, u, hu, i, g, ⟨v, -, hg⟩, one⟩ := exists_inert h.field hS
  obtain ⟨d, hd, val⟩ := i.val hu tw dg hk
  obtain ⟨F, l, ker, s⟩ := exists_step (A := ∅) h.field hV.fixed hu (fun _ h => (not_above h).elim) not_above hg (one ▸ one_ne_zero)
  have a : w.resDeg K.G ≤ w.resDeg F.G := Nat.le_of_dvd (w.resDeg_pos F.K) (w.resDeg_dvd l.le)
  have b := Nat.le_of_dvd pos (dvd_of_mul_right_dvd nd)
  have c : w.resDeg K.G ≠ w.resDeg F.G := fun e => by
    obtain ⟨φ, m, f⟩ := w.exists_isFrob F.K
    exact one_ne_zero ((i.frob w tw ⟨φ, l.le m⟩ ⟨l.le m, by rwa [e]⟩).symm.trans ((ker _).1 m))
  obtain ⟨L, l', t, r⟩ := ih (D + 1 - w.resDeg F.G) (by omega) (h.split (thin h) l fun w hw g hg => (ker ⟨g, hg.2⟩).2 (i.wild w hw _ hg.1)).1
    ((ker ⟨k, hk⟩).2 (val.trans ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mul_dvd_mul_left (w.resDeg_pos K.K) (hd ▸ nd))))) rfl
  exact ⟨L, l'.trans l.le, .head s t, r⟩

end ArtinAllFields.EF.MC.TupleDescent.DescentTower
