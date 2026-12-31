import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.ArchimedeanFactor
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part23
open ComplementsTheory
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace} {n : ℕ}

def far (n : ℕ) : Set GQ := {g | ∃ w : QPlace, n < w.char ∧ g ∈ w.I}

theorem exists_eq_conj {c : GQ} (h : GaloisLiftingCohomology.GaloisCohomology.Conj c) : ∃ g : GQ, c = g * Qb.conj * g⁻¹ := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨g, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC φ (Subsingleton.elim _ _)
  exact ⟨g, AlgEquiv.ext fun x => g.symm_apply_eq.1 (Qb.toC.injective ((h x).trans (Qb.toComplex_conj _).symm))⟩

theorem mem_gal (g : GQ) : g ∈ TB9.Gal ⊥ := by rw [TB9.Gal, IntermediateField.fixingSubgroup_bot]; trivial

theorem same_iff (x y : QPlace) : TC9.Same ⊥ x.ideal y.ideal ↔ x.char = y.char :=
  ⟨fun ⟨g, _, e⟩ => by rw [QPlace.ext (y := g • x) e, QPlace.char_smul],
    fun h => (QPlace.exists_smul_eq h).imp fun g e => ⟨mem_gal g, congrArg QPlace.ideal e.symm⟩⟩

theorem exists_reps (n : ℕ) : ∃ T, GaloisLiftingCohomology.GaloisCohomology.Reps ⊥ T ∧ ∀ w : QPlace, GaloisLiftingCohomology.GaloisCohomology.Out ⊥ T w.ideal ↔ n < w.char := by
  classical
  choose! P hP using @QPlace.exists_char_eq
  refine ⟨((Finset.Iic n).filter Nat.Prime).image fun l => (@P l).ideal, ?_⟩
  simp only [GaloisLiftingCohomology.GaloisCohomology.Reps, GaloisLiftingCohomology.GaloisCohomology.Out, Finset.forall_mem_image, Finset.mem_filter, Finset.mem_Iic, same_iff]
  exact ⟨⟨fun _ _ => QPlace.isMaximal _, fun a ha b hb e => by rw [hP ha.2, hP hb.2] at e; rw [e]⟩, fun w =>
    ⟨fun h => not_le.1 fun l => h ⟨l, w.char_prime⟩ (hP w.char_prime), fun h a ha => by rw [hP ha.2]; omega⟩⟩

theorem exists_bilin [Module (ZMod p) M] [Module (ZMod p) M'] [IsAddCyclic A] (B : M →+ M' →+ A) :
    ∃ b : M →ₗ[ZMod p] M' →ₗ[ZMod p] ZMod p, ∀ x y x' y', b x y = b x' y' ↔ B x y = B x' y' := by
  let S := (nsmulAddMonoidHom p : A →+ A).ker
  have m (x : M) (y : M') : B x y ∈ S := show p • B x y = 0 by rw [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  obtain ⟨e, he⟩ : ∃ e : S →+ ZMod p, Injective e := by
    have : Nat.card S ∣ p := IsAddCyclic.exponent_eq_card (α := S) ▸ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => Subtype.ext x.2
    rcases (Nat.dvd_prime hp.out).1 this with h | h
    · have := (Nat.card_eq_one_iff_unique.1 h).1; exact ⟨0, injective_of_subsingleton _⟩
    · have e := addEquivOfAddCyclicCardEq (h.trans (Nat.card_zmod p).symm); exact ⟨e, e.injective⟩
  exact ⟨AddMonoidHom.toZModLinearMap p (.mk' (fun x => (e.comp ((B x).codRestrict S (m x))).toZModLinearMap p) fun a b =>
    LinearMap.ext fun y => (congrArg e (Subtype.ext (by simp))).trans (e.map_add ⟨_, m a y⟩ ⟨_, m b y⟩)),
    fun _ _ _ _ => he.eq_iff.trans Subtype.ext_iff⟩

theorem rat_le [IsAddCyclic A] (tA : IsTorsionKilledByPow p A) (hn : p ≤ n) (d : Dual (levelFilter (far n)) (tw (ratCyclotomicCharacter p) A) ρ ρ' B) (t : ∀ m : M, p • m = 0)
    {T} (hT : GaloisLiftingCohomology.GaloisCohomology.Reps ⊥ T) (out : ∀ w : QPlace, GaloisLiftingCohomology.GaloisCohomology.Out ⊥ T w.ideal ↔ n < w.char) {r : ℕ}
    (hr : ∀ c, GaloisLiftingCohomology.GaloisCohomology.Conj c → p ^ r ≤ Nat.card (Set.range fun m => m + ρ c m)) :
    Finite (TrivialisedCocycles (levelFilter (far n)) (fun P : T => QPlace.D ⟨P, hT.1 P P.2⟩) ρ) ∧
      Nat.card (TrivialisedCocycles (levelFilter (far n)) (fun P : T => QPlace.D ⟨P, hT.1 P P.2⟩) ρ) * p ^ r ≤ Nat.card (Z (levelFilter (far n)) ρ') := by
  have := AddCommGroup.zmodModule t; have := AddCommGroup.zmodModule (d.tors t)
  have := d.left.finite; have := d.right.finite
  let lin {M : Type} [AddCommGroup M] [Module (ZMod p) M] {ρ : GQ → M →+ M} (m : Mod (levelFilter (far n)) (Nat.card A) ρ) (g : GQ) : M ≃ₗ[ZMod p] M :=
    ⟨(ρ g).toZModLinearMap p, ρ g⁻¹, fun x => by simp [← m.mul, m.one], fun x => by simp [← m.mul, m.one]⟩
  have ev {Q : GQ → Prop} : (∀ᶠ g in levelFilter (far n), Q g) ↔ (∃ N : TB9.Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ TB9.Gal N, Q g) ∧
      ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → GaloisLiftingCohomology.GaloisCohomology.Out ⊥ T P → ∀ g ∈ TB9.Ine P, Q g :=
    and_congr (krullTopology_mem_nhds_one_iff ℚ Qb _) ⟨fun h P m o g hg => h ⟨⟨P, m⟩, (out ⟨P, m⟩).1 o, hg⟩,
      fun h g ⟨w, hw, hg⟩ => h _ w.2 ((out w).2 hw) g hg⟩
  obtain ⟨b, hb⟩ := exists_bilin (p := p) B
  have b0 (x : M) (y : M') : b x y = 0 → B x y = 0 := by simpa using (hb x y 0 0).1
  have S : GaloisLiftingCohomology.GaloisCohomology.Setup p ⊥ (ZMod p) M M' (lin d.left) (lin d.right) b T := by
    refine ⟨hp.out, ⟨inferInstance, .ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv⟩, inferInstance, by simp, inferInstance, inferInstance,
      fun a _ b _ => LinearEquiv.ext (d.left.mul a b), fun a _ b _ => LinearEquiv.ext (d.right.mul a b),
      (ev.1 d.left.triv).1.imp fun N h => ⟨h.1, fun g _ hg => LinearEquiv.ext (h.2 g hg)⟩,
      fun x h => d.sepLeft x fun y => b0 _ _ (h y), fun x h => d.sepRight x fun y => b0 _ _ (h y), fun g _ k hk x y => ?_, hT, ?_,
      fun P m o h => ((out ⟨P, m⟩).1 o).not_ge ((QPlace.char_eq_of_mem hp.out h).trans_le hn),
      fun P m o g hg => LinearEquiv.ext ((ev.1 d.left.triv).2 P m o g hg.1)⟩
    · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ 1)
      have t' (y : M') : p ^ 1 • y = 0 := by rw [pow_one, d.tors t]
      rw [← nsmul_eq_mul, ← map_nsmul, hb, ← pmul_eq_of_cast t' (Cheb.toZModPow_padicCyclotomicCharacter hz (hk z (by simpa using hz.pow_eq_one))), map_pmul ⟨1, t'⟩ tA]
      exact d.equiv g x y
    · obtain ⟨w, hw⟩ := QPlace.exists_char_eq hp.out
      exact by_contra fun h => ((out w).1 fun P hP => (h ⟨P, hP⟩).elim).not_ge (hw.trans_le hn)
  have card (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] : p ^ Module.finrank (ZMod p) V = Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have H := GaloisLiftingCohomology.GaloisCohomology.greenberg_wiles_inequality p ⊥ (ZMod p) M M' _ _ b T ∅ 0 r 0 S (by simp [GaloisLiftingCohomology.GaloisCohomology.Reps]) (by simp) (by simp) (by simp) (by simp)
    (fun c _ hc => (Nat.pow_le_pow_iff_right hp.out.one_lt).1 (by rw [GaloisLiftingCohomology.GaloisCohomology.rk, card]; exact hr c hc)) (.inl rfl)
  rw [GaloisLiftingCohomology.GaloisCohomology.U.span_selmerCocyclePairs, GaloisLiftingCohomology.GaloisCohomology.U.span_dualSelmerCocycles] at H
  obtain ⟨f1, f2, le⟩ := H
  replace le := Nat.pow_le_pow_right hp.out.pos le
  rw [Finset.card_empty, add_zero, add_zero, pow_add, card, card] at le
  have := @Module.finite_of_finite _ _ _ _ _ _ f1
  let i (x : TrivialisedCocycles (levelFilter (far n)) (fun P : T => QPlace.D ⟨P, hT.1 P P.2⟩) ρ) : GaloisLiftingCohomology.GaloisCohomology.U.ZcS ⊥ (lin d.left) T ∅ 0 :=
    ⟨(fun g => x.1.1 g, x.1.2), ⟨fun a b => x.2.1.1 a b, (ev.1 x.2.1.2).1.imp fun N h => ⟨h.1, fun g => h.2 g⟩⟩,
      fun P g hg => x.2.2 P g (QPlace.ext hg), fun P m o _ g => (ev.1 x.2.1.2).2 P m o g, by simp⟩
  have hi : Injective i := fun x y e => Subtype.ext (Prod.ext (funext fun g => congrArg (·.1.1 ⟨g, mem_gal g⟩) e) (congrArg (·.1.2) e))
  exact ⟨.of_injective i hi, (Nat.mul_le_mul (Nat.card_le_card_of_injective i hi)
    (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left _ Module.finrank_pos))).trans (le.trans_eq (Nat.card_congr
    ⟨fun x => ⟨fun g => x.1 ⟨g, mem_gal g⟩, fun a b => x.2.1.1 ⟨a, mem_gal a⟩ ⟨b, mem_gal b⟩,
      ev.2 ⟨x.2.1.2.imp fun N h => ⟨h.1, fun g => h.2 ⟨g, _⟩⟩, fun P m o g => x.2.2.1 P m o ⟨g, _⟩⟩⟩,
    fun x => ⟨fun g => x.1 g, ⟨fun a b => x.2.1 a b, (ev.1 x.2.2).1.imp fun N h => ⟨h.1, fun g => h.2 g⟩⟩,
      fun P m o g => (ev.1 x.2.2).2 P m o g, by simp⟩, fun _ => rfl, fun _ => rfl⟩))⟩

theorem le_of_saturated [Finite ι] (hv : ALevel p U v) (hn : p ≤ n) (ram : ∀ w : QPlace, n < w.char → w.I ≤ U)
    (sat : ∀ x : QPlace, x.char ≤ n ↔ ∃ i, ∃ g ∈ U, g • v i = x) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v))
    (hM : ∀ m : M, p • m = 0) : Nat.card (TrivialisedCocycles (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ)) * ar U (res U ρ') ≤
      Nat.card (Z (fil U (InertiaOutsidePlaces U v)) (res U ρ')) := by
  have := d.finiteA; have := d.cyclic; have := d.left.finite; have := U.quotient_finite_of_isOpen hv.isOpen
  have du := dual_res d t (out_eps hv)
  have fin := finite_Z hv.isOpen du.right
  have e : fil U (InertiaOutsidePlaces U v) = fil U (far n) := Filter.ext' fun P => by
    rw [ev_fil, ev_fil]
    exact and_congr_right' (forall_congr' fun g => imp_congr_left ((and_iff_right g.2).trans
      (exists_congr fun w => and_congr_left' (by rw [← not_le, sat]; simp))))
  rw [e, fil] at du fin ⊢
  have hU : ∀ᶠ g in levelFilter (far n), g ∈ U := ⟨hv.isOpen.mem_nhds U.one_mem, fun g ⟨w, hw, hg⟩ => ram w hw hg⟩
  have conj (t : GQ) : Tendsto (fun g => t⁻¹ * (g * t)) (levelFilter (far n)) (levelFilter (far n)) :=
    .sup_sup (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (tendsto_principal_principal.2 fun g ⟨w, hw, hg⟩ =>
      ⟨t⁻¹ • w, by simpa, by simpa [QPlace.mem_I_smul, mul_assoc]⟩)
  obtain ⟨B', d'⟩ := dual_ind hU conj (mod_tw (J := far n) d.tors fun j ⟨w, hw, hg⟩ => Cheb.padicCyclotomicCharacter_inertia (v := w) (by omega) hg) du
  obtain ⟨T, hT, out⟩ := exists_reps n
  obtain ⟨k, hk⟩ := card_eq_pow d.left.tors
  obtain ⟨a₁, a₂⟩ := archimedeanFactor_dual hv.complex d.tors du d.card_eq
  rw [hk, ← pow_mul] at a₁
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ a₁)
  obtain ⟨f, l1⟩ := rat_le d.tors hn d' (fun f => funext fun x => hM _) hT out (r := r) fun c hc => by
    obtain ⟨g, rfl⟩ := exists_eq_conj hc
    rw [← hr]
    exact a₂ g
  rw [← hr] at l1
  have l2 := card_Z_ind du.right
  rw [d.card_eq] at l2
  have l3 := card_trivialisedCocycles_ind_ge hU conj du.left v (fun P : T => ⟨P, hT.1 P P.2⟩) hv.inj
    (fun P g => (sat _).1 (by rw [QPlace.char_smul, ← not_lt, ← out]; exact fun h => h P P.2 ⟨1, one_mem _, (one_smul _ _).symm⟩))
    (fun i => by_contra fun h => ((sat (v i)).2 ⟨i, 1, U.one_mem, one_smul _ _⟩).not_gt ((out _).1 fun P hP s =>
      h ⟨⟨P, hP⟩, QPlace.exists_smul_eq ((same_iff ⟨P, hT.1 P hP⟩ _).1 s).symm⟩)) f
  exact Nat.le_of_mul_le_mul_right ((mul_right_comm _ _ _).trans_le ((Nat.mul_le_mul_right _ l3).trans
    ((mul_right_comm _ _ _).trans_le ((Nat.mul_le_mul_right _ l1).trans l2)))) (pow_pos Nat.card_pos _)

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
