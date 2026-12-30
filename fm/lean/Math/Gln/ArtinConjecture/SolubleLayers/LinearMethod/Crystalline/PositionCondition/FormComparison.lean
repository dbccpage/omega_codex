import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.Multivector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.BorelWeil

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Tate Lines

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {ι : Type} [Fintype ι] [DecidableEq ι] {χ : S.X} {Q : n → Marked p} {x : S.Pos A} {F : S.Frames} (D : X.Kur F.blocks)

local notation "𝐫" => IsJet.r (C := C) (A := A)

theorem hol_evC (a) : Chars.Hol (evC X · a) := fun U u => ((X.point.hol_ev (p := p) (C := C) a U u).unif.map ⟨(𝐫).toLinearMap, S.continuous_linear _⟩).approx

theorem exists_generic (hQ : X.AreLines Q) : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (ψ : Λ' X →+* R) (θ : Finset n → R),
    Injective ψ ∧ (∀ a : R, IsNilpotent a ∨ IsUnit a) ∧
    ((∃ J, IsUnit (θ J)) → θ ∈ (letI := ψ.toAlgebra; Rep.forms (K := X.K) (Λ' X) (X.univ.map ψ) X.T Q (rws X ψ Q))) ∧
    ∀ (k : ℕ) (P : ∀ (R : Type) [CommRing R], (Λ' X →+* R) → (Finset n → R) → R),
      (∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') ψ d, f (P R ψ d) = P R' (f.comp ψ) (f ∘ d)) →
      (∀ ψ (u : A) d, P A ψ (u • d) = u ^ k * P A ψ d) → P R ψ θ = 0 →
      ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → P A (evA X χ) (D.D Q χ x) = 0 := by
  obtain ⟨θ, e, ov, e0, near, fm⟩ := D.bdry Q hQ true
  let 𝔽 := FractionRing (S.E.𝔸 X.Λ)
  have i1 := IsFractionRing.injective (S.E.𝔸 X.Λ) 𝔽
  have inj : Injective (algebraMap (Λ' X) 𝔽) := i1.comp (Edge.algebraMap_injective (E := S.E) (Λ := X.Λ))
  have := inj.nontrivial
  have nil : ∀ a : 𝔽, IsNilpotent a ∨ IsUnit a := fun a => by
    obtain ⟨⟨b, c⟩, k⟩ := IsLocalization.surj (nonZeroDivisors (S.E.𝔸 X.Λ)) a
    exact (nilpotent_or X b).imp (fun h => ((IsLocalization.map_units 𝔽 c).isNilpotent_mul_unit_of_commute_iff (.all _ _)).1 (k ▸ h.map _))
      fun h => isUnit_of_mul_isUnit_left (k ▸ IsLocalization.map_units 𝔽 ⟨b, h⟩)
  refine ⟨𝔽, inferInstance, .of_isUnit_or_isUnit_one_sub_self fun a => (nil a).symm.imp_right (·.isUnit_one_sub), algebraMap _ _, algebraMap _ 𝔽 ∘ θ, inj, nil,
    fun ⟨J, u⟩ => ?_, fun k P nat hom z => ?_⟩
  · rw [toAlgebra_algebraMap]; exact fm rfl ⟨J, fun h => u.not_isNilpotent (h.map _)⟩
  have ev : ∀ χ d, (P _ MvPolynomial.C MvPolynomial.X).eval₂ (X.point.evHom (p := p) χ) d = P A (evA X χ) d := fun χ d =>
    (nat _ _ (MvPolynomial.eval₂Hom (evA X χ) d) _ _).trans (congrArg₂ _ (by ext; simp) (by ext; simp))
  have := density F D hQ (P _ MvPolynomial.C MvPolynomial.X)
  simp only [ev] at this
  refine this ⟨_, hol_evC e, ne_iff.2 (exists_ev_ne X e0), ?_⟩
  let j := (algebraMap (Λ' X) (S.E.𝔸 X.Λ)).codRestrict (Bdry.dagger (S.E.I X.Λ) (S.E.T X.Λ)) fun a => Bdry.isOver_algebraMap a
  have z : P _ j (fun J => ⟨θ J, ov J⟩) = 0 := (map_eq_zero_iff ((algebraMap (S.E.𝔸 X.Λ) 𝔽).comp (SubringClass.subtype _))
    (i1.comp Subtype.val_injective)).1 ((nat _ _ _ _ _).trans z)
  have z : Filter.Germ.coeRingHom (S.E.near C) (P _ (RingHom.pi (evA X)) fun J => S.E.val X.ι (θ J)) = 0 := by
    rw [← map_zero (Edge.valGerm (E := S.E) (C := C) X.point), ← z, nat, nat]
    exact congrArg₂ _ (RingHom.ext fun a => Filter.Germ.coe_eq.2 ((Edge.val_algebraMap (E := S.E) X.point).mono fun _ h => (h a).symm)) rfl
  filter_upwards [near, Filter.Germ.coe_eq.1 z] with χ near z g ne x m
  obtain ⟨u, hu⟩ := near g x m
  rw [← (((CrystallineBlocks.isUnit_iff C (a := evA X χ e)).2 ne).pow k).mul_right_eq_zero, ← hom,
    show evA X χ e • D.D Q χ x = u • fun J => S.E.val X.ι (θ J) χ from funext hu, hom]
  exact mul_eq_zero_of_right _ ((nat _ _ (Pi.evalRingHom (fun _ => A) χ) (RingHom.pi (evA X)) fun J => S.E.val X.ι (θ J)).symm.trans z :)

theorem exists_scale {R σ Ω : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (i : σ) (u : R) (U : Submodule R (Ω → R)) {y : σ → _} (h : ∀ k, y k ∈ U) :
    ∃ z : σ → _, (∀ k, z k ∈ U) ∧ pl z = u • pl y :=
  ⟨update y i (u • y i), (forall_update_iff y fun _ => (· ∈ U)).2 ⟨U.smul_mem _ (h i), fun k _ => h k⟩, by rw [← plA_apply, plA.map_update_smul]; simp⟩

variable (h : χ ∈ S.gen)
include h

set_option maxHeartbeats 800000 in
theorem Test.exists_isLift_isProportionalOn (T : Test X Q (pts h)) (f0 : evC X χ T.f ≠ 0) : ∃ m, IsLift X χ m ∧ IsProportionalOn χ Q D m := by
  have := CrystallineBlocks.isLocalRing C A
  have := S.charZero
  have : IsArtinianRing A := .of_finite C A
  have : Algebra ℚ A := ((algebraMap C A).comp (algebraMap ℚ C)).toAlgebra
  obtain ⟨i⟩ : Nonempty S.Slot := by
    obtain ⟨_, e, -⟩ := (X.line _ X.nonempty.some_mem C X.ι₀ (NeZero.ne _).isUnit).exists_unit
    obtain ⟨j, -⟩ := Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one e)
    exact ⟨(S.v, j), 1, S.two_le _⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have fu : IsUnit (evA X χ T.f) := (CrystallineBlocks.isUnit_iff C).2 f0
  obtain ⟨R, _, _, ψ, θ, inj, nil, fm, den⟩ := exists_generic D T.lines
  obtain ⟨J, uJ⟩ : ∃ J, IsUnit (θ J) := by
    obtain ⟨x, I, m, one⟩ := exists_pos h
    exact ((T.unit_iff h D f0 m).2 ⟨I, ne_zero_of_eq_one one⟩).imp fun J u => (nil _).resolve_left fun ⟨k, z⟩ =>
      u.not_isNilpotent ⟨k, den k (fun _ _ _ d => d J ^ k) (by simp) (by simp [mul_pow]) z χ h x m⟩
  obtain ⟨⟨u, y, my, eθ⟩, full⟩ := T.full (by simp [Finset.mul_sum]) ψ inj
    ((nil _).resolve_left fun k => f0 (((IsNilpotent.map_iff inj).1 k).map _).eq_zero) θ (fm ⟨J, uJ⟩) J uJ
  obtain ⟨onto, ties⟩ := full _ fu
  obtain ⟨y, my, ey⟩ := exists_scale i u _ my
  rw [← T.multivectorForm_plucker, ← _root_.map_smul, ← ey] at eθ
  have eΨ : T.Ψ.map ψ *ᵥ θ = ψ T.f • pl y := eθ ▸ T.inv ψ y my
  have lin : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → evA X χ T.f • D.D Q χ x = T.Δ (evA X χ) (T.Z D χ x) := fun x m => funext fun J =>
    sub_eq_zero.1 (den 1 (fun _ _ ψ d => ψ T.f * d J - T.Δ ψ (T.Ψ.map ψ *ᵥ d) J) (by simp [Test.Δ, mulVec, dotProduct])
      (by intros; simp [mulVec_smul]; ring) (by rw [eΨ]; simp [eθ]) χ h x m)
  obtain ⟨z, -, ez⟩ := exists_scale i (ψ T.f) _ my
  have pure : ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → ∀ I J, pl (ctr (T.Z D χ x) I) J = T.Z D χ x I ^ r * T.Z D χ x J := fun x m I J =>
    sub_eq_zero.1 (den (r + 1) (fun _ _ ψ d => pl (ctr (T.Ψ.map ψ *ᵥ d) I) J - (T.Ψ.map ψ *ᵥ d) I ^ r * (T.Ψ.map ψ *ᵥ d) J)
      (by unfold ctr; simp [map_plucker₂, mulVec, dotProduct]) (fun ψ u d => by
        rw [mulVec_smul, show ctr (u • T.Ψ.map ψ *ᵥ d) I = fun k => u • ctr (T.Ψ.map ψ *ᵥ d) I k from rfl, plucker_smul₂, hr]; simp; ring)
      (by rw [eΨ, ← ez, plucker_ctr_plucker, hr]; exact sub_self _) χ h x m)
  clear den fm full
  obtain ⟨c, c0, H⟩ := T.residual h D f0
  have max : ∀ a, a ∈ IsLocalRing.maximalIdeal A ↔ 𝐫 a = 0 := fun a => (CrystallineBlocks.isUnit_iff C).not_left
  have seg : ∀ M w I, segre (a := fun b : S.β => S.a b.1) M w I = pl (fun k => M *ᵥ flat (S.vec (fun k => lift h k.1 (w k)) k) ∘ pts h) I := fun M w I =>
    congrArg det (Matrix.ext fun l k => by
      simp only [of_apply, mulVec, dotProduct]
      rw [Fintype.sum_sigma, Fintype.sum_eq_single k.1 fun b n => by simp [Site.vec, pts, n]]; simp [Site.vec, pts])
  obtain ⟨Y, hY⟩ : ∃ Y : MultilinearMap A _ (_ → A), ∀ w (I : S.Slot → _), Y w I = c⁻¹ • T.Z D χ (fun k => lift h k.1 (w k)) (pts h ∘ I) :=
    ⟨c⁻¹ • (LinearMap.funLeft A A fun I : S.Slot → _ => pts h ∘ I).compMultilinearMap ((T.Z D χ).compLinearMap fun k => lift h k.1), fun _ _ => rfl⟩
  obtain ⟨u, M, M1, hM⟩ := borelWeil (a := fun b : S.β => S.a b.1) (fun _ => S.two_le _) Y (fun w b k l n e => funext fun I => by
      rw [hY, T.Z_apply, D.alt Q T.lines χ h _ (fun _ => lift_mem h _ _) b k l n (congrArg (lift h b) e)]; simp)
    (fun w I => by
      rw [max, map_sub, sub_eq_zero, hY, _root_.map_smul, (H _ fun _ => lift_mem h _ _).1, smul_eq_mul, inv_mul_cancel_left₀ c0, seg, ← funext red_vec]
      simp only [one_mulVec]; exact ((map_plucker₂ (𝐫).toRingHom).trans rfl).symm)
    (fun w ⟨I, un⟩ => by
      rw [hY, Algebra.smul_def] at un
      obtain ⟨v, hv⟩ := ((isUnit_of_mul_isUnit_right un).pow r).exists_left_inv
      obtain ⟨z, -, ez⟩ := exists_scale i (c⁻¹ • v) ⊤ (y := ctr (T.Z D χ fun k => lift h k.1 (w k)) (pts h ∘ I)) fun _ => trivial
      refine ⟨of fun j k => z k (pts h j), fun J => .trans ?_ (congrFun ez.symm (pts h ∘ J))⟩
      rw [hY, Pi.smul_apply, pure _ fun _ => lift_mem h _ _, smul_assoc, smul_eq_mul, ← mul_assoc, hv, one_mul])
  obtain ⟨s, hs⟩ := (LinearMap.funLeft A A (pts h) ∘ₗ (LocalCohomologyAboveP X (evA X χ)).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun c => let ⟨y, a, b⟩ := onto c; ⟨⟨y, a⟩, b⟩)
  obtain ⟨m, mem, em⟩ : ∃ m : S.V A →ₗ[A] Ω S → A, (∀ w, m w ∈ LocalCohomologyAboveP X (evA X χ)) ∧ ∀ w, m w ∘ pts h = M *ᵥ flat w ∘ pts h :=
    ⟨Submodule.subtype _ ∘ₗ s ∘ₗ M.mulVecLin ∘ₗ LinearMap.funLeft A A (pts h) ∘ₗ flat.toLinearMap, fun _ => (s _).2, fun _ => LinearMap.congr_fun hs _⟩
  refine ⟨m, fun w => ⟨mem w, fun k => sub_eq_zero.1 ((coords_pts h).1 _ (Submodule.sub_mem _ (lc_red (mem w)) (lc_C.2 fun b => Site.red_mem (k b)))
    (funext fun j => sub_eq_zero.2 ((congrArg 𝐫 (congrFun (em w) j)).trans ?_)))⟩, fun x k _ => ?_⟩
  · have : ∀ l, 𝐫 (M j l) = 𝐫 (if j = l then 1 else 0) := fun l => by
      rw [← sub_eq_zero, ← map_sub, ← max, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]; simpa [one_apply] using congrFun₂ M1 j l
    simp [mulVec, dotProduct, this]
  obtain ⟨a, g, sel, e⟩ := ties (m ∘ S.vec x) fun _ => mem _
  refine ⟨fu.unit⁻¹.1 * (c • u.1 * a), g, sel, fu.smul_left_cancel.1 ?_⟩
  rw [smul_smul, ← mul_assoc, fu.mul_val_inv, one_mul, mul_smul, ← e, lin x k, ← T.multivectorForm_plucker, ← _root_.map_smul]
  obtain ⟨w, rfl⟩ : ∃ w : ∀ k : S.Slot, _, x = fun k => lift h k.1 (w k) := ⟨_, funext fun j => at_self (bas h j.1).span _ (k j)⟩
  refine congrArg ((of T.δ).map (evA X χ) *ᵥ ·) (funext fun I => ?_)
  have := hM w I
  rw [hY, inv_smul_eq_iff₀ c0, seg, ← smul_mul_assoc] at this
  simp only [← em] at this; exact this

variable {D} in
theorem IsProportionalOn.sub {m} (t : IsProportionalOn χ Q D m) (hQ : X.AreLines Q) (e : ι ↪ n) : IsProportionalOn χ (Q ∘ e) D m := fun x k ⟨J, u⟩ => by
  have := S.charZero
  rw [funext (D.sub Q e hQ χ h x k)] at u ⊢
  exact (t x k ⟨_, u⟩).sub (by simpa using (NeZero.ne (p : C)).isUnit.map (algebraMap C A)) hQ e u

theorem exists_isLift_forall_isProportionalOn : ∃ m, IsLift X χ m ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] (Q : n → _), X.AreLines Q → IsProportionalOn χ Q D m := by
  have co := coords_pts (X := X) h
  obtain ⟨W₀, l₀, -, lg₀⟩ := exists_large X h.1 co X.level.toIsPrimeSet
  obtain ⟨T₀, f₀⟩ := exists_test X h.1 co l₀ (lg₀ _ l₀ fun q => ⟨q, rfl⟩)
  obtain ⟨m, l, t⟩ := T₀.exists_isLift_isProportionalOn D h f₀
  refine ⟨m, l, fun Q hQ => ?_⟩
  obtain ⟨W, lW, out, lg⟩ := exists_large X h.1 co (Bundle.level (Bundle.level X.level (Subtype.val : W₀ → _)) Q).toIsPrimeSet
  have step : ∀ {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] (Q : n → _), X.AreLines Q → (∀ q ∈ W, q.w ∉ primes X.K Q) →
      ∀ (e : ι ↪ n ⊕ W) (T : Test X (Sum.elim Q Subtype.val ∘ e) (pts h)), evC X χ T.f ≠ 0 → IsProportionalOn χ (Sum.elim Q Subtype.val ∘ e) D m →
      IsProportionalOn χ Q D m ∧ IsProportionalOn χ (Subtype.val : W → _) D m := fun Q hQ out e T f0 t => by
    have ne : ∀ i (q : W), ∀ g ∈ X.K.toSubgroup, g • (Q i).w ≠ q.1.w := fun i q g a b => out q q.2 (Set.mem_iUnion.2 ⟨i, g, a, b⟩)
    have ls : X.AreLines (Sum.elim Q (Subtype.val : W → _)) := ⟨⟨Sum.rec hQ.deep lW.deep, Sum.rec hQ.not_mem lW.not_mem, by
      rintro (i | i) (j | j) g a b
      exacts [congrArg _ (hQ.inj i j g a b), (ne i j g a b).elim, (ne j i _ (inv_mem a) (inv_smul_eq_iff.2 b.symm)).elim, congrArg _ (lW.inj i j g a b)]⟩,
      Sum.rec hQ.unr lW.unr, Sum.rec hQ.frob lW.frob⟩
    obtain ⟨T', f'⟩ := exists_test X h.1 co ls (lg _ ls fun q => ⟨.inr q, rfl⟩)
    obtain ⟨m', l', t'⟩ := T'.exists_isLift_isProportionalOn D h f'
    suffices IsProportionalOn χ (Sum.elim Q (Subtype.val : W → _)) D m from ⟨this.sub h ls .inl, this.sub h ls .inr⟩
    intro x k un
    obtain ⟨u, hu⟩ := T.Z_eq h D f0 l t
    obtain ⟨u', hu'⟩ := T.Z_eq h D f0 l' (t'.sub h ls e)
    obtain ⟨I, z⟩ := (T'.unit_iff h D f' k).1 un
    have le := Submodule.span_le.2 (Set.range_subset_iff.2 (mem_span_of_pl_eq_smul (y := m ∘ S.vec x) (u := u'⁻¹.1 * u)
      (by rw [mul_smul, ← (hu x k).1, (hu' x k).1, smul_smul, u'.inv_mul, one_smul]) ((CrystallineBlocks.isUnit_iff C).2 ((l'.pl k I).trans_ne z))))
    obtain ⟨a, g, s, e⟩ := t' x k un
    exact ⟨a, g, fun i => ⟨(s i).1, (s i).2.imp fun _ h => ⟨le h.1, h.2⟩⟩, e⟩
  obtain ⟨T, f⟩ := exists_test X h.1 co lW (lg _ lW fun q => ⟨q, rfl⟩)
  exact (step Q hQ (fun q a b => out q a (.inr b)) .inr T f (step _ l₀ (fun q a b => out q a (.inl (.inr b))) .inl T₀ f₀ t).2).1

end ArtinSoluble.L.Crys.PositionCondition
