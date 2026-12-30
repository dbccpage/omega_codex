import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.L.Fix.Grp
open IsLocalRing
open MonoidAlgebra (single mapRingHom)
variable {p : ℕ} [Fact p.Prime] {U R K : Type} [CommGroup U] [Fintype U] [CommRing R] [CommRing K]

theorem complete_radical [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete I.radical R := by
  obtain ⟨k, hk⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  have le (n) : I.radical ^ ((k + 1) * n) • (⊤ : Submodule R R) ≤ I ^ n • ⊤ := Submodule.smul_mono_left <| by
    rw [pow_mul]; exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right k.le_succ).trans hk) n
  refine { haus' := fun x h => IsHausdorff.haus' (I := I) x fun n => (h _).mono (le n), prec' := fun f h => ?_ }
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) (fun n => f ((k + 1) * n)) fun l => (h (Nat.mul_le_mul_left _ l)).mono (le _)
  exact ⟨x, fun n => (h (Nat.le_mul_of_pos_left n k.succ_pos)).trans
    ((hx n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono I.le_radical n)))⟩

variable (U) in
def rad (I : Ideal R) : Ideal (MonoidAlgebra R U) := (I.map (algebraMap R _)).radical

instance [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete (rad U I) (MonoidAlgebra R U) :=
  have := IsNoetherianRing.of_finite R (MonoidAlgebra R U)
  have := (IsAdicComplete.map_algebraMap_iff (S := MonoidAlgebra R U) I (MonoidAlgebra R U)).2 (CA.isAdicComplete_of_finite I)
  complete_radical _

theorem mem_rad {I : Ideal R} {r : R} (h : r ∈ I) : algebraMap R _ r ∈ rad U I := Ideal.le_radical (Ideal.mem_map_of_mem _ h)

theorem single_sub_mem (hU : IsPGroup p U) {I : Ideal R} (hp : (p : R) ∈ I) (u : U) {r s : R} (h : r - s ∈ I) :
    single u r - algebraMap R _ s ∈ rad U I := by
  obtain ⟨k, hk⟩ := hU u
  obtain ⟨y, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (MonoidAlgebra.of R U u - 1) 1 k
  rw [sub_add_cancel, ← map_pow, hk, map_one, one_pow] at e
  have : MonoidAlgebra.of R U u - 1 ∈ rad U I := ⟨p ^ k, Ideal.mem_of_dvd _
    ⟨-(MonoidAlgebra.of R U u - 1) * y, by rw [map_natCast]; linear_combination -e⟩ (Ideal.mem_map_of_mem _ hp)⟩
  convert add_mem (Ideal.mul_mem_left _ (algebraMap R _ r) this) (mem_rad h) using 1
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_sub]; ring

def val (j : R →+* K) (η : U →* K) : MonoidAlgebra R U →+* K := MonoidAlgebra.liftNCRingHom j η fun _ _ => .all _ _
@[simp] theorem val_single (j : R →+* K) (η : U →* K) (u r) : val j η (single u r) = j r * η u := by simp [val]

theorem norm_eq {Λ : Type} [CommRing Λ] [IsDomain Λ] [Algebra Λ K] [Module.Flat Λ K] (j : R →+* K) {η : U → U →* Λ} (inj : η.Injective)
    (x : MonoidAlgebra R U) : j (Algebra.norm R x) = ∏ i, val j ((algebraMap Λ K).toMonoidHom.comp (η i)) x := by
  classical
  let b := MonoidAlgebra.basis U R
  let V : Matrix U U Λ := .of fun i u => η i u
  have h0 : V.det ≠ 0 := fun h => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    exact v0 (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U Λ).comp η inj) v
      (by rw [← hv, Matrix.vecMul_eq_sum]; rfl)))
  have k (i y) : ∑ u, algebraMap Λ K (η i u) * j (b.repr y u) = val j ((algebraMap Λ K).toMonoidHom.comp (η i)) y := by
    conv_rhs => rw [← b.sum_repr y, map_sum]
    simp [b, mul_comm]
  have : (algebraMap Λ K).mapMatrix V * j.mapMatrix (Algebra.leftMulMatrix b x) =
      .diagonal (fun i => val j ((algebraMap Λ K).toMonoidHom.comp (η i)) x) * (algebraMap Λ K).mapMatrix V := by
    ext i u
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, V, Matrix.of_apply, k]
    simp [b]
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero h0) ?_
  simp only [Algebra.smul_def]
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, this, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

variable {G H G' H' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] [CommGroup H'] [TopologicalSpace H'] [IsFiniteZpModule p H']
  (Λ : Type) {Λ₁ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ₁] [CA.IsCNL Λ₁] [PComplete p Λ₁]
  (hU : IsPGroup p U) (φ : G →ₜ* H) (π : G →* U)

variable (p) {Λ} in
theorem mem_max {x : Iwasawa Λ H} (h : Iwasawa.aug Λ H x ∈ maximalIdeal Λ) : x ∈ maximalIdeal (Iwasawa Λ H) := fun u => h (u.map _)

include hU in
theorem exists_tw₀ : ∃! F : Iwasawa Λ G →+* MonoidAlgebra (Iwasawa Λ H) U,
    (∀ a, F (algebraMap Λ _ a) = single 1 (algebraMap Λ _ a)) ∧ ∀ g, F (Iwasawa.of Λ g) = single (π g) (Iwasawa.of Λ (φ g)) := by
  have hp : (p : Iwasawa Λ H) ∈ maximalIdeal _ := mem_max p (by rw [map_natCast]; exact PComplete.mem_maximalIdeal p Λ)
  have hp' := map_natCast (algebraMap (Iwasawa Λ H) (MonoidAlgebra (Iwasawa Λ H) U)) p ▸ mem_rad (U := U) hp
  have k (g) : single (π g) (Iwasawa.of Λ (φ g)) - 1 ∈ rad U (maximalIdeal _) := single_sub_mem hU hp _ (s := 1) (mem_max p (by simp))
  exact existsUnique_of_exists_of_unique ⟨Iwasawa.eval (algebraMap _ _) (rad U (maximalIdeal _))
    (MonoidAlgebra.singleHom.comp (((Iwasawa.of Λ).comp φ.toMonoidHom).prod π)).toHomUnits (.of_sub_one_mem hp' k),
      Iwasawa.eval_algebraMap _ _ _ _, Iwasawa.eval_of _ _ _ _⟩
    fun F F' a b => Iwasawa.ringHom_ext' _ hp' (fun g => a.2 g ▸ k g) (fun _ => by rw [a.1, b.1]) fun _ => by rw [a.2, b.2]

def tw₀ := (exists_tw₀ Λ hU φ π).choose
@[simp] theorem tw₀_algebraMap (a) : tw₀ Λ hU φ π (algebraMap Λ _ a) = single 1 (algebraMap Λ _ a) := (exists_tw₀ Λ hU φ π).choose_spec.1.1 a
@[simp] theorem tw₀_of (g) : tw₀ Λ hU φ π (Iwasawa.of Λ g) = single (π g) (Iwasawa.of Λ (φ g)) := (exists_tw₀ Λ hU φ π).choose_spec.1.2 g

variable {φ} {E : Edge p G} {F : Edge p H} {E' : Edge p G'} {F' : Edge p H'} (h : E.IsHom F φ)

variable (F) in
theorem p_mem : (p : F.𝔸 Λ) ∈ F.𝕀 Λ := map_natCast (algebraMap (Iwasawa Λ H) (F.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (F.natCast_mem_I Λ)

include h in
theorem I_le : E.I Λ ≤ (rad U (F.𝕀 Λ)).comap ((mapRingHom U (algebraMap _ (F.𝔸 Λ))).comp (tw₀ Λ hU φ π)) := by
  refine E.I_le (fun a ha => ?_) fun d hd e => ?_
  · rw [Ideal.mem_comap, RingHom.comp_apply, tw₀_algebraMap, MonoidAlgebra.mapRingHom_single]
    exact mem_rad (Ideal.mem_map_of_mem _ (F.algebraMap_mem_I ha))
  · rw [Ideal.mem_comap, map_sub, map_one, RingHom.comp_apply, tw₀_of, MonoidAlgebra.mapRingHom_single]
    have := Ideal.mem_map_of_mem (algebraMap _ (F.𝔸 Λ)) (F.of_sub_one_mem_I Λ (h.mem d hd) ((h.ker d hd).2 e))
    rw [map_sub, map_one] at this
    exact single_sub_mem hU (p_mem Λ F) _ this

variable {Λ}
def tw : E.𝔸 Λ →+* MonoidAlgebra (F.𝔸 Λ) U := Bdry.lift (rad U (F.𝕀 Λ)) _ (Ideal.map_le_iff_le_comap.2 (I_le Λ hU π h)) <| by
  have := isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (rad U (F.𝕀 Λ)))
  refine .of_map (Ideal.Quotient.mk (rad U (F.𝕀 Λ))) _ ?_
  convert ((F.isUnit_of_sub_mem (x := Iwasawa.of Λ (φ E.γ) - 1) (h.mem _ E.γ_mem) (mt (h.ker _ E.γ_mem).1 E.ℓ_γ) (by simp)).map
    (algebraMap _ _)).map (Ideal.Quotient.mk (rad U (F.𝕀 Λ))) using 1
  refine Ideal.Quotient.eq.2 ?_
  simp only [Edge.T, map_sub, map_one, RingHom.comp_apply, tw₀_of, MonoidAlgebra.mapRingHom_single, sub_sub_sub_cancel_right]
  exact single_sub_mem hU (p_mem Λ F) _ (by simp)

theorem tw_algebraMap (a : Iwasawa Λ G) : tw hU π h (algebraMap _ (E.𝔸 Λ) a) = mapRingHom U (algebraMap _ _) (tw₀ Λ hU φ π a) :=
  Bdry.lift_algebraMap ..

theorem tw_aeval (P : Polynomial Λ) (g : G) : tw hU π h (algebraMap _ (E.𝔸 Λ) (P.aeval (Iwasawa.of Λ g))) =
    P.aeval (single (π g) (F.univ Λ (φ g) : F.𝔸 Λ)) := by
  simp only [tw_algebraMap, Polynomial.aeval_def, Polynomial.hom_eval₂, tw₀_of, MonoidAlgebra.mapRingHom_single]
  congr 1
  exact RingHom.ext fun a => by
    simp only [RingHom.comp_apply, tw_algebraMap, tw₀_algebraMap, MonoidAlgebra.mapRingHom_single]
    rw [← IsScalarTower.algebraMap_apply]; rfl

theorem tw_map {φ' : G' →ₜ* H'} (h' : E'.IsHom F' φ') (π' : G' →* U) {α β} (a : E.IsHom E' α) (b : F.IsHom F' β)
    (e : ∀ g, φ' (α g) = β (φ g) ∧ π' (α g) = π g) (x : E.𝔸 Λ) :
    tw hU π' h' (Edge.map a (.id Λ) x) = mapRingHom U (Edge.map b (.id Λ)) (tw hU π h x) := by
  have k : (tw₀ Λ hU φ' π').comp (Iwasawa.push Λ α).toRingHom = (mapRingHom U (Iwasawa.push Λ β).toRingHom).comp (tw₀ Λ hU φ π) :=
    (exists_tw₀ Λ hU (β.comp φ) π).unique (by simp [e]) (by simp)
  refine DFunLike.congr_fun (Bdry.hom_ext (rad U (F'.𝕀 Λ)) (F := (tw hU π' h').comp (Edge.map a (.id Λ)))
    (F' := (mapRingHom U (Edge.map b (.id Λ))).comp (tw hU π h)) (fun y hy => ?_) fun y => ?_) x
  · rw [RingHom.comp_apply, Edge.map_algebraMap, tw_algebraMap]
    exact I_le Λ hU π' h' (a.I_le (.id Λ) hy)
  · have k := DFunLike.congr_fun k y
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at k
    ext u : 2
    simp [tw_algebraMap, k]

include hU in
theorem sub_one_mem (η : U →* Λ₁ˣ) (u : U) : (η u : Λ₁) - 1 ∈ maximalIdeal Λ₁ := by
  have : CharP (ResidueField Λ₁) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue Λ₁), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p Λ₁)
  obtain ⟨k, hk⟩ := hU u
  rw [← residue_eq_zero_iff, ← pow_eq_zero_iff (NeZero.ne (p ^ k)), map_sub, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
    ← map_pow, hk]
  simp

theorem map_mem (j : Λ →+* Λ₁) [IsLocalHom j] {x} (hx : x ∈ E.𝕀 Λ) : Edge.map h j x ∈ F.𝕀 Λ₁ :=
  (Ideal.map_le_iff_le_comap (K := (F.𝕀 Λ₁).comap (Edge.map h j))).2 (fun a ha => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (h.I_le j ha)) hx

theorem map_map' {Λ₂ : Type} [CommRing Λ₂] [CA.IsCNL Λ₂] [PComplete p Λ₂] {β γ} (b : F.IsHom F' β) (c : E.IsHom F' γ)
    (e : ∀ g, β (φ g) = γ g) (j : Λ →+* Λ₁) [IsLocalHom j] (j' : Λ₁ →+* Λ₂) [IsLocalHom j'] (x) :
    Edge.map b j' (Edge.map h j x) = Edge.map c (j'.comp j) x := by
  obtain rfl : β.comp φ = γ := ContinuousMonoidHom.ext e
  exact Edge.map_map ..

theorem val_tw (j : Λ →+* Λ₁) [IsLocalHom j] (η : U →* Λ₁ˣ) (x : E.𝔸 Λ) :
    val (F.spec j) ((algebraMap Λ₁ _).toMonoidHom.comp ((Units.coeHom Λ₁).comp η)) (tw hU π h x) =
      Edge.map h (.id Λ₁) (E.twist (η.comp π) (fun _ => sub_one_mem hU η _) (E.spec j x)) := by
  have hη (g) : (η.comp π g : Λ₁) - 1 ∈ _ := sub_one_mem hU η (π g)
  have hp := PComplete.mem_maximalIdeal p Λ₁
  have k : (val (Iwasawa.mapCoeff H j) ((algebraMap Λ₁ _).toMonoidHom.comp ((Units.coeHom Λ₁).comp η))).comp (tw₀ Λ hU φ π) =
      ((Iwasawa.push Λ₁ φ).comp (Iwasawa.twist _ hp _ (.of_sub_one_mem hp hη))).toRingHom.comp (Iwasawa.mapCoeff G j) :=
    Iwasawa.ringHom_ext' (p := p) (maximalIdeal _) (mem_max p (by rwa [map_natCast])) (fun g => mem_max p (by simpa using hη g))
      (by simp) (by simp [mul_comm])
  refine (DFunLike.congr_fun (Bdry.hom_ext (F.𝕀 Λ₁) (F := (Edge.map h (.id Λ₁)).comp ((E.twist _ hη).comp (E.spec j)))
    (F' := (val (F.spec j) _).comp (tw hU π h)) (fun y hy => ?_) fun y => ?_) x).symm
  · exact map_mem h _ ((Submodule.sub_mem_iff_left (E.𝕀 Λ₁) (map_mem E.isHom_id j (Ideal.mem_map_of_mem _ hy))).1 (E.twist_sub_mem _ hη _))
  · refine Eq.trans (by simp) ((congrArg (algebraMap _ (F.𝔸 Λ₁)) (DFunLike.congr_fun k y)).symm.trans ?_)
    simp only [RingHom.comp_apply, tw_algebraMap]
    induction tw₀ Λ hU φ π y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | single => simp [← IsScalarTower.algebraMap_apply]

end ArtinSoluble.L.Fix.Grp
