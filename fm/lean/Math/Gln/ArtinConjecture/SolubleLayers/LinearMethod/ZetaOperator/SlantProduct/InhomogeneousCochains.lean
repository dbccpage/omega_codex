import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SlantProduct.CapProduct

noncomputable section
open Matrix Function
namespace ArtinSoluble.L.Op.Slant
open Z.K
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {R δ δ' δ'' A B I I' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [Fintype δ''] [DecidableEq δ'']
  {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {k : Ker K N R δ δ'} {η : AdelicCochain K N R δ'}
  {ρ : Representation R L.U (δ → R)} {ρ' : Representation R L'.U (δ' → R)} {n : ℕ}

theorem exists_cap_eq (f : Chain K N) (s : List (GL (Fin N) K)) :
    ∃ (n : ℕ) (m : Fin n → ℤ) (s' : Fin n → List (GL (Fin N) K)) (t : Fin n → List (GL (Fin N) K × GL (Fin N) K)) (a' : Fin n → FiniteAdelicGeneralLinear₂ K N),
      (∀ i, (s' i).length = s.length) ∧ ∀ (R δ δ' : Type) [CommRing R] [Fintype δ'] (k : Ker K N R δ δ') η a,
        cap f k η s a = ∑ i, m i • (η (s' i) (a' i) ᵥ* k (t i) a (a' i)) := by
  choose J _ m t ne h using fun x : f.support => exists_ez_eq_sum_zsmul s (x.1.1.drop (s.length - 1))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ x, J x)
  replace e := e.symm
  refine ⟨n, (fun i => (-1) ^ s.length * f i.1 * m _ i.2) ∘ e, fun i => (e i).1.1.1.take s.length, (fun i => t _ i.2) ∘ e, fun i => (e i).1.1.2,
    fun i => List.length_take_of_le ?_, fun R δ δ' _ _ k η a => ?_⟩
  · have := mt List.drop_eq_nil_iff.2 (ne _ (e i).2).1; omega
  refine .trans ?_ (e.sum_comp fun i => ((-1) ^ s.length * f i.1 * m _ i.2) • (η (i.1.1.1.take s.length) i.1.1.2 ᵥ* k (t _ i.2) a i.1.1.2)).symm
  rw [cap, integ, Finsupp.sum, ← Finset.sum_coe_sort, Fintype.sum_sigma]
  simp only [h, Finset.sum_apply, Pi.smul_apply, vecMul_sum, vecMul_smul, Finset.smul_sum, mul_smul]

theorem toCo_ofFn (c : (Fin n → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ L.U ρ) (v : Fin (n + 1) → GL (Fin N) K) (a) :
    toCo c (.ofFn v) a = (c fun i => (v i.castSucc)⁻¹ * v i.succ).1 ((iK K N (v 0))⁻¹ * a) := by
  have e : ∀ i, v i = (List.ofFn v).getD i 1 := fun i => by rw [List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_ofFn]
  rw [toCo, if_pos List.length_ofFn]
  generalize List.ofFn v = s at e
  simp only [e]; rfl

theorem toCo_deg (c : (Fin n → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ L.U ρ) {s} (h : List.length s ≠ n + 1) : toCo c s = 0 := funext fun _ => if_neg h

theorem list_cases (n : ℕ) (s : List I) : s.length ≠ n ∨ ∃ v : Fin n → I, .ofFn v = s :=
  (ne_or_eq ..).imp_right (by rintro rfl; exact ⟨_, s.ofFn_get⟩)

theorem toCo_d (c : (Fin n → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ L.U ρ) : toCo (ρ := ρ) (n := n + 1) (((ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).d n (n + 1)).hom c) = cob (toCo c) := by
  have d : ((ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).d n (n + 1)).hom c = fun g : Fin (n + 1) → GL (Fin N) K =>
      ArtinGalois.Z.EquivariantFunctionsRep₂ L.U ρ (g 0) (c fun i => g i.succ) + ∑ j : Fin (n + 1), (-1 : R) ^ (j.1 + 1) • c (j.contractNth (· * ·) g) := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; rfl
  rw [d]; funext s
  obtain h | ⟨v, rfl⟩ := list_cases (n + 2) s
  · rw [toCo_deg _ h, cob_congr fun t _ _ => toCo_deg c (by omega), cob_zero]
  funext a
  rw [cob_apply, cob_ofFn, Fin.sum_univ_succ]
  simp only [toCo_ofFn, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  refine congrArg₂ _ (by simp [ArtinGalois.Z.EquivariantFunctionsRep₂, mul_assoc]) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.succ_succAbove_zero]
  refine congrArg (fun g => (-1 : R) ^ (j.1 + 1) • (c g).1 _) (funext fun i => ?_)
  rw [← Fin.inv_partialProd_mul_eq_contractNth, eq_inv_smul_iff.2 (Fin.partialProd_left_inv v)]
  simp [mul_assoc]

theorem toCo_inj : Injective (toCo (ρ := ρ) (n := n)) := fun c c' e => funext fun g => Subtype.ext (funext fun a => by
  simpa only [toCo_ofFn, Fin.partialProd_right_inv, Fin.partialProd_zero, map_one, inv_one, one_mul] using congrFun₂ e (.ofFn (Fin.partialProd g)) a)

def trunc (n : ℕ) : AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ := .pi fun s => if s.length = n then .proj s else 0

theorem trunc_apply (η : AdelicCochain K N R δ) (s) : trunc n η s = if s.length = n then η s else 0 := by rw [trunc, LinearMap.pi_apply]; split_ifs <;> rfl

variable (ρ n) in
def toL : (ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).X n →ₗ[R] AdelicCochain K N R δ where
  toFun := toCo (ρ := ρ) (n := n)
  map_add' _ _ := funext₂ fun _ _ => ite_add_zero
  map_smul' _ _ := funext₂ fun _ _ => by simp only [Pi.smul_apply]; unfold toCo; rw [smul_ite_zero]; rfl

theorem toListCochain_differential (c) : toL ρ (n + 1) (((ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).d n (n + 1)).hom c) = cob (toL ρ n c) := toCo_d c

theorem hom_ext_toListCochain {M : ModuleCat R} {a b : M ⟶ (ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).X n} (h : ∀ c, toL ρ n (a.hom c) = toL ρ n (b.hom c)) : a = b :=
  ModuleCat.hom_ext (LinearMap.ext fun c => toCo_inj (h c))

theorem trunc_eq {η : AdelicCochain K N R δ} (h : ∀ s, s.length ≠ n → η s = 0) : trunc n η = η :=
  funext fun s => (trunc_apply ..).trans (ite_eq_left_iff.2 fun e => (h s e).symm)

variable (hρ : ∀ u x, ρ u⁻¹ x = x ᵥ* L.σ u) (hρ' : ∀ u x, ρ' u⁻¹ x = x ᵥ* L'.σ u)
include hρ

theorem isCo_toCo (c : (Fin n → GL (Fin N) K) → ArtinGalois.Z.EquivariantFunctions₃ L.U ρ) : L.IsCo (toCo c) where
  nil := toCo_deg c (by simp)
  left γ s a := by
    obtain h | ⟨v, rfl⟩ := list_cases (n + 1) s
    · simp [toCo, h]
    · rw [List.map_ofFn, toCo_ofFn, toCo_ofFn]; simp [mul_assoc]
  right u s a := by
    unfold toCo; split_ifs
    · rw [← mul_assoc, (c _).2 u, hρ]
    · simp

theorem exists_toListCochain_eq_trunc {η} (h : L.IsCo η) (n) : ∃ c, toL ρ n c = trunc (n + 1) η := by
  let c (g : Fin n → GL (Fin N) K) : ArtinGalois.Z.EquivariantFunctions₃ L.U ρ := ⟨η (.ofFn (Fin.partialProd g)), fun u a => by rw [h.right, hρ]⟩
  refine ⟨c, funext fun s => show toCo c s = _ from ?_⟩
  obtain e | ⟨v, rfl⟩ := list_cases (n + 1) s
  · rw [trunc_apply, if_neg e, toCo_deg c e]
  funext a
  rw [trunc_apply, if_pos List.length_ofFn, toCo_ofFn]
  refine (h.left (v 0) ..).symm.trans ?_
  rw [mul_inv_cancel_left, List.map_ofFn]
  exact congrArg (fun v => η (.ofFn v) a) (Fin.partialProd_left_inv v)

include hρ'

theorem exists_lift (D : AdelicCochain K N R δ' →ₗ[R] AdelicCochain K N R δ) (h : ∀ η, L'.IsCo η → L.IsCo (D η)) (i j) :
    ∃ d : (ArtinGalois.Z.LevelCochainComplex₄ L'.U ρ').X i ⟶ (ArtinGalois.Z.LevelCochainComplex₄ L.U ρ).X j, ∀ c, toL ρ j (d.hom c) = trunc (j + 1) (D (toL ρ' i c)) :=
  have m : ∀ c, (trunc (j + 1) ∘ₗ D ∘ₗ toL ρ' i) c ∈ LinearMap.range (toL ρ j) := fun c => exists_toListCochain_eq_trunc hρ (h _ (isCo_toCo hρ' c)) j
  ⟨ModuleCat.ofHom (.codRestrictOfInjective _ (toL ρ j) toCo_inj m), LinearMap.codRestrictOfInjective_comp_apply _ (toL ρ j) toCo_inj m⟩

theorem exists_hom (hk : IsKer L L' r k) (closed : cob k = 0) (hf : IsFund f) : ∃ Z : ArtinGalois.Z.LevelCochainComplex₄ L'.U ρ' ⟶ ArtinGalois.Z.LevelCochainComplex₄ L.U ρ,
    ∀ n c, toL ρ n ((Z.f n).hom c) = cap (f L'.U) k (toL ρ' n c) := by
  choose l m s' t a' hl e using exists_cap_eq (f L'.U)
  choose d hd using fun n => exists_lift hρ hρ' ⟨⟨cap (f L'.U) k, fun _ _ => funext₂ fun s a => by
    simp only [Pi.add_apply, e, add_vecMul, smul_add, Finset.sum_add_distrib]⟩, fun c _ => funext₂ fun s a => by
    simp only [Pi.smul_apply, e, smul_vecMul, Finset.smul_sum, RingHom.id_apply, smul_comm c]⟩ (fun η _ => isCo_cap hk _ η) n n
  replace hd : ∀ n c, toL ρ n ((d n).hom c) = cap (f L'.U) k (toL ρ' n c) := fun n c => (hd n c).trans (trunc_eq fun s h => funext fun a =>
    (e s R δ δ' k _ a).trans (Finset.sum_eq_zero fun i _ => by rw [show toL ρ' n c (s' s i) = 0 from toCo_deg c (hl s i ▸ h)]; simp))
  refine ⟨⟨d, ?_⟩, hd⟩
  rintro n _ rfl
  refine hom_ext_toListCochain fun c => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [toListCochain_differential, hd, hd, toListCochain_differential]
  exact cob_cap hk closed hf (isCo_toCo hρ' c)

theorem homotopy {F} (h : NullHtpy L L' F) (Z : ArtinGalois.Z.LevelCochainComplex₄ L'.U ρ' ⟶ ArtinGalois.Z.LevelCochainComplex₄ L.U ρ) (hZ : ∀ n c, toL ρ n ((Z.f n).hom c) = F (toL ρ' n c)) :
    Nonempty (Homotopy Z 0) := by
  obtain ⟨D, h⟩ := h
  choose d hd using exists_lift hρ hρ' D fun η m => (h η m).1
  refine ⟨(Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => hom_ext_toListCochain fun c => ?_)).trans (.nullHomotopy' fun i j _ => d i j)⟩
  obtain ⟨m, e⟩ := h (toL ρ' n c) (isCo_toCo hρ' c)
  have tc : ∀ η : AdelicCochain K N R δ, trunc (n + 1) (cob η) = cob (trunc n η) := fun η => funext fun s => by
    rw [trunc_apply]; split_ifs
    · exact cob_congr fun t _ _ => by rw [trunc_apply, if_pos (by omega)]
    · exact cob_zero.symm.trans (cob_congr fun t _ _ => by rw [trunc_apply, if_neg (by omega)])
  rw [← trunc_eq (n := n + 1) (η := toL ρ n ((Z.f n).hom c)) fun _ => toCo_deg _, hZ, e, map_add, tc]
  rcases n with _ | n
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right (k₀ := 0 + 1) rfl (by simp), ModuleCat.hom_comp, LinearMap.comp_apply, hd, toListCochain_differential, add_eq_right]
    refine (congrArg cob ?_).trans cobHom.map_zero
    exact funext fun s => (trunc_apply ..).trans (ite_eq_right_iff.2 fun e => by rw [List.length_eq_zero_iff.1 e, m.nil])
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := n) (k₀ := n + 1 + 1) rfl rfl, ModuleCat.hom_add, LinearMap.add_apply, map_add]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hd, toListCochain_differential, toListCochain_differential, hd, add_comm]

end ArtinSoluble.L.Op.Slant
