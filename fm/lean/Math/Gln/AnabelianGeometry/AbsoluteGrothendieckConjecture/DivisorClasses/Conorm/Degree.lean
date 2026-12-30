import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Divisors

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {k' : Type} [Field k'] [IsAlgClosed k'] {k'' : Type} [Field k'']
  [IsAlgClosed k''] {X : Cv k} {Z : Cv k'} {U : Cv k''}

theorem deg_ineq {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {γ : ℤ} (hγ : IsRiemannGenus k X.F γ) {D : Dv k X.F} (hD : deg D = γ) :
    0 ≤ deg (divisorConorm₂ a D) := by
  have h1 := hγ.1 D
  obtain ⟨f, -, hf⟩ := (riemannRochDim_pos_iff D).1 (by omega)
  have h2 := divisor_deg_nonneg_of_forall_nonneg (con_nonneg (Z := Z) a (E := D + dv k f) fun V => by
    rw [Finsupp.add_apply, principalDivisor_apply₂]; linarith [hf V])
  rwa [map_add, deg_add, conorm_dv ha, deg_principal_divisor_eq_zero₃, add_zero] at h2

theorem deg_con1 {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) (P Q : Place k X.F) :
    deg (placeConorm a P) = deg (placeConorm a Q) := by
  obtain ⟨γ, hγ⟩ := riemann (k := k) (F := X.F)
  have key : ∀ n : ℤ, 0 ≤ (γ + n) * deg (placeConorm a P) + -n * deg (placeConorm a Q) := fun n => by
    have := deg_ineq ha hγ (D := Finsupp.single P (γ + n) + Finsupp.single Q (-n))
      (by rw [deg_add, deg_single, deg_single]; ring)
    rwa [map_add, deg_add, con_single, con_single, deg_smul, deg_smul] at this
  generalize deg (placeConorm a P) = p at key ⊢
  generalize deg (placeConorm a Q) = q at key ⊢
  by_contra hne
  have h1 := key (-((|γ * p| + 1) * (p - q)))
  have h2 : 0 < (p - q) * (p - q) := mul_self_pos.2 (sub_ne_zero.2 hne)
  have h3 := le_abs_self (γ * p)
  have h4 := abs_nonneg (γ * p)
  have h5 : (|γ * p| + 1) * 1 ≤ (|γ * p| + 1) * ((p - q) * (p - q)) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith

theorem deg_con {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) (P : Place k X.F) (E : Dv k X.F) :
    deg (divisorConorm₂ a E) = deg (placeConorm a P) * deg E := by
  induction E using Finsupp.induction_linear with
  | zero => rw [map_zero, deg_zero, deg_zero, mul_zero]
  | add D E hD hE => rw [map_add, deg_add, deg_add, hD, hE, mul_add]
  | single V n => rw [con_single, deg_smul, deg_single, deg_con1 ha V P, mul_comm]

theorem conorm_mem_Dz {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {E : Dv k X.F} (hE : E ∈ DegreeZeroDivisors₂ X) : divisorConorm₂ a E ∈ DegreeZeroDivisors₂ Z := by
  obtain ⟨P⟩ := exists_place (k := k) (F := X.F)
  rw [mem_Dz_iff_deg_eq_zero] at hE ⊢
  rw [deg_con ha P, hE, mul_zero]

theorem exists_place_over_of_transcendental {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {x : X.F} (hx : Transcendental k' (a x))
    (V : Place k X.F) : ∃ W : Place k' Z.F, W.1.comap a = V.1 := by
  by_contra hV
  have h0 : placeConorm a V = 0 := Finsupp.ext fun W => con1_not fun h => hV ⟨W, h⟩
  obtain ⟨W, hW⟩ := exists_zero hx
  have hx0 : a x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hW1 : 1 ≤ ord W (a x) := ((val_lt_one_iff W _).1 hW).resolve_left hx0
  by_cases hP : ∃ P : Place k X.F, W.1.comap a = P.1
  · obtain ⟨P, hP⟩ := hP
    have h1 : deg (placeConorm a P) = 0 := by rw [deg_con1 ha P V, h0, deg_zero]
    have h2 : (0 : Dv k' Z.F) = placeConorm a P :=
      eq_of_le_of_deg (Finsupp.le_def.2 (con1_nonneg a P)) (by rw [h1, deg_zero])
    have h3 := con1_over hP
    have h4 := one_le_ord_map_of_isUnif hP (isUnif_uniformizer P)
    rw [← h2, Finsupp.zero_apply] at h3
    omega
  · have := ord_map_eq_zero_of_comap_eq_top (place_comap_eq_top_of_forall_ne ha fun P h => hP ⟨P, h⟩) x
    omega

theorem transcendental_map_of_mapsConstantsToConstants {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {x : X.F} (hx : Transcendental k' (a x)) {z : X.F}
    (hz : Transcendental k z) : Transcendental k' (a z) := by
  intro h
  obtain ⟨c, hc⟩ := const_of_algebraic h
  obtain ⟨V, hV⟩ := exists_zero hz
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  have hV1 : 1 ≤ ord V z := ((val_lt_one_iff V _).1 hV).resolve_left hz0
  obtain ⟨W, hW⟩ := exists_place_over_of_transcendental ha hx V
  have h1 := ord_map_eq_ord_map_unif_mul_ord hW (isUnif_uniformizer V) z
  have h2 := one_le_ord_map_of_isUnif hW (isUnif_uniformizer V)
  rw [hc, ord_const] at h1
  nlinarith

omit [IsAlgClosed k] [IsAlgClosed k'] [IsAlgClosed k''] in
theorem mapsConstantsToConstants_comp {a : X.F →+* Z.F} {b : Z.F →+* U.F} (ha : MapsConstantsToConstants a) (hb : MapsConstantsToConstants b) : MapsConstantsToConstants (b.comp a) :=
  fun c => by
    obtain ⟨d, hd⟩ := ha c
    obtain ⟨e, he⟩ := hb d
    exact ⟨e, by rw [RingHom.comp_apply, hd, he]⟩

theorem con_comp (a : X.F →+* Z.F) {b : Z.F →+* U.F} (hb : MapsConstantsToConstants b) (E : Dv k X.F) :
    divisorConorm₂ (b.comp a) E = divisorConorm₂ b (divisorConorm₂ a E) := by
  refine Finsupp.ext fun T => ?_
  have hc : T.1.comap (b.comp a) = (T.1.comap b).comap a := rfl
  by_cases hW : ∃ W : Place k' Z.F, T.1.comap b = W.1
  · obtain ⟨W, hW⟩ := hW
    rw [hW] at hc
    rw [con_over hW (isUnif_uniformizer W)]
    by_cases hV : ∃ V : Place k X.F, W.1.comap a = V.1
    · obtain ⟨V, hV⟩ := hV
      rw [con_over (hc.trans hV) (isUnif_uniformizer V), con_over hV (isUnif_uniformizer V), RingHom.comp_apply,
        ord_map_eq_ord_map_unif_mul_ord hW (isUnif_uniformizer W), mul_assoc]
    · rw [con_none fun V h => hV ⟨V, hc.symm.trans h⟩, con_none fun V h => hV ⟨V, h⟩, mul_zero]
  · rw [place_comap_eq_top_of_forall_ne hb fun W h => hW ⟨W, h⟩] at hc
    rw [con_none (a := b) fun W h => hW ⟨W, h⟩, con_none fun V h => V.2.2 (h.symm.trans hc)]

theorem con_id (E : Dv k X.F) : divisorConorm₂ (RingHom.id X.F) E = E := by
  refine Finsupp.ext fun V => ?_
  rw [con_over (V := V) rfl (isUnif_uniformizer V), RingHom.id_apply, ord_unif V (isUnif_uniformizer V), one_mul]

def divisorClassConorm {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) : J X →+ J Z :=
  QuotientAddGroup.map ((PrincipalDivisors₂ X).addSubgroupOf (DegreeZeroDivisors₂ X)) ((PrincipalDivisors₂ Z).addSubgroupOf (DegreeZeroDivisors₂ Z))
    (((divisorConorm₂ a).comp (DegreeZeroDivisors₂ X).subtype).codRestrict (DegreeZeroDivisors₂ Z) fun E => conorm_mem_Dz ha E.2) fun E hE => by
      obtain ⟨f, hf⟩ := (mem_Pr_iff_exists_isDiv _).1 (AddSubgroup.mem_addSubgroupOf.1 hE)
      exact AddSubgroup.mem_addSubgroupOf.2 ((mem_Pr_iff_exists_isDiv _).2 ⟨a f, con_isDiv ha hf⟩)

theorem isPull_conJ {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) : IsPull a (divisorClassConorm ha) := by
  rintro x E D ⟨hE, rfl⟩ hD
  obtain rfl := (pull_iff_eq_divisorConorm a E D).1 hD
  exact ⟨conorm_mem_Dz ha hE, rfl⟩

theorem isPull_pull_of_mapsConstantsToConstants {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) : IsPull a (pull a) := by
  have h : ∃ φ : J X →+ J Z, IsPull a φ := ⟨_, isPull_conJ ha⟩
  rw [pull, dif_pos h]
  exact h.choose_spec

theorem rep_pull_divisorConorm {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {x : J X} {E : Dv k X.F} (h : Rep x E) :
    Rep (pull a x) (divisorConorm₂ a E) := isPull_pull_of_mapsConstantsToConstants ha x E _ h ((pull_iff_eq_divisorConorm a E _).2 rfl)

theorem divisorClass_pull_comp {a : X.F →+* Z.F} {b : Z.F →+* U.F} (ha : MapsConstantsToConstants a) (hb : MapsConstantsToConstants b) :
    pull (b.comp a) = (pull b).comp (pull a) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨E, hE⟩ := exists_divisorClass_rep x
  have h1 := rep_pull_divisorConorm (mapsConstantsToConstants_comp ha hb) hE
  rw [con_comp a hb] at h1
  exact divisorClass_eq_of_rep_of_rep h1 (rep_pull_divisorConorm hb (rep_pull_divisorConorm ha hE))

theorem divisorClass_pull_id : pull (RingHom.id X.F) = AddMonoidHom.id (J X) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨E, hE⟩ := exists_divisorClass_rep x
  have h1 := rep_pull_divisorConorm (a := RingHom.id X.F) (fun c => ⟨c, rfl⟩) hE
  rw [con_id] at h1
  exact divisorClass_eq_of_rep_of_rep h1 hE

theorem trans_semi {τ : k → k'} (hτ : Function.Surjective τ) {a : X.F →+* Z.F} (h : Semi (X := X) (Y := Z) τ a)
    {z : X.F} (hz : Transcendental k z) : Transcendental k' (a z) := by
  intro h1
  obtain ⟨d, hd⟩ := const_of_algebraic h1
  obtain ⟨c, rfl⟩ := hτ d
  rw [← h c] at hd
  exact hz (by rw [a.injective hd]; exact isAlgebraic_algebraMap c)

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
