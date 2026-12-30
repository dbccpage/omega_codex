import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.IntegralClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.ComplexModel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.SingleFormEigenvalue
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open C.Rec (Pole)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  {L L' : Level K N ℂ_[p] δ} {η θ : AdelicCochain K N ℂ_[p] δ} {l : (δ → ℂ_[p]) →+ δ → ℂ_[p]} {S : Set (RamanujanSelberg.Pl K)}

variable (l) in
def mp : AdelicCochain K N ℂ_[p] δ →+ AdelicCochain K N ℂ_[p] δ := .mk' (fun η s a => l (η s a)) fun _ _ => funext₂ fun _ _ => l.map_add _ _

@[simp] theorem mp_apply (s a) : mp l η s a = l (η s a) := rfl

theorem cob_mp : cob (mp l η) = mp l (cob η) := Cl.cob_hom (fun x a => l (x a)) (fun _ _ => funext fun _ => l.map_add _ _) η

variable (l L L') in
def Maps : Prop := ∀ u : L'.U, ∃ h : u.1 ∈ L.U, ∀ x, l (x ᵥ* L.σ ⟨u, h⟩) = l x ᵥ* L'.σ u

theorem Maps.isCo (h : Maps L L' l) (c : L.IsCo η) : L'.IsCo (mp l η) :=
  ⟨funext fun a => by simp [c.nil], by simp [c.left], fun u s a => (h u).elim fun m e => (congrArg l (c.right ⟨u, m⟩ s a)).trans (e _)⟩

theorem Maps.exact (h : Maps L L' l) : Exact L.IsCo η → Exact L'.IsCo (mp l η) := fun ⟨_, c, e⟩ => ⟨_, h.isCo c, by rw [cob_mp, e]⟩

theorem exact_trunc (n : ℕ) (h : Exact L.IsCo η) : Exact L.IsCo fun s => if s.length = n + 1 then η s else 0 := by
  obtain ⟨ξ, c, rfl⟩ := h
  refine ⟨fun s => if s.length = n then ξ s else 0, ⟨by simp [c.nil], fun γ s a => ?_, fun u s a => ?_⟩, funext fun s => ?_⟩
  · rw [List.length_map]; split_ifs <;> simp [c.left]
  · split_ifs <;> simp [c.right]
  · split_ifs
    exacts [Z.K.cob_congr fun t _ e => if_pos (by omega), (Z.K.cob_congr fun t _ e => if_neg (by omega)).trans Z.K.cob_zero]

theorem exact_heckeOperator (std : L.IsStd p S 1) {w} (hw : w ∈ tame p K \ S) (y e) (h : Exact L.IsCo η) :
    Exact L.IsCo (Cl.hop (Cl.finite_orbit y).toFinset (finitePlaceInclusion₂ w ·.out) e η) := by
  obtain ⟨ξ, c, rfl⟩ := h
  refine ⟨_, ⟨?_, ?_, fun u => Cl.heckeOperator_mul_right₃ (fun g m t a => ?_) (std.le _ u.2 w) (c.right u) y e⟩, Cl.coboundary_hop_comm _ _ _⟩
  · funext a; simp [Cl.heckeOperator_apply₂, c.nil]
  · simp [Cl.heckeOperator_apply₂, c.left, mul_assoc]
  have pt (T : Set (RamanujanSelberg.Pl K)) (h : w ∈ T) : part T (finitePlaceInclusion₂ w g) = finitePlaceInclusion₂ w g := by
    rw [← AdelicRules.component_localEmbedding₃ g, AdelicRules.localEmbedding_cpt_eq_part, AdelicRules.part_part, Set.inter_eq_right.2 (by simpa)]
  obtain ⟨u, e, -⟩ := std.full (finitePlaceInclusion₂ w g) fun v => by
    obtain rfl | n := eq_or_ne v w
    exacts [by rwa [AdelicRules.component_localEmbedding₃], AdelicRules.cpt_jF_of_ne n g ▸ one_mem _]
  rw [pt _ hw] at e
  rw [← e, c.right, std.σ_eq u (by rw [e, pt _ hw.1])]; simp

def cochainCoordinate (M : Matrix δ δ ℂ_[p]) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ) : AdelicCochain K N ℂ_[p] δ →ₗ[ℂ_[p]] ℂ_[p] :=
  ⟨⟨fun η => (η x.1 x.2.1 ᵥ* M) x.2.2, by simp [add_vecMul]⟩, by simp [smul_vecMul]⟩

variable (C : Fam.Coef p) (M : (Matrix δ δ ℂ_[p])ˣ)

theorem exists_cycle [IsTotallyComplex K] (std : L.IsStd p S 1) (int : ∀ u i j, (M.val * L.σ u * M⁻¹.val) i j ∈ C.Br) {H} (cl : IsClass L.IsCo H η)
    (ne : ¬ Exact L.IsCo η) (eig : ∀ᶠ w in cofinite, w ∈ tame p K \ S ∧ ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N,
      eigen w (H w) j ∈ C.Br ∧ Exact L.IsCo (sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) η - eigen w (H w) j • η)) :
    ∃ (θ : _) (z : _ →₀ C.Br), IsClass L.IsCo H θ ∧ (∀ x, cochainCoordinate M⁻¹.val x θ ∈ C.Br) ∧
      ∀ ξ (c : ℂ_[p]), Exact L.IsCo (ξ - c • θ) → ∑ x ∈ z.support, z x * cochainCoordinate M⁻¹.val x ξ = c := by
  let L' : Level K N ℂ_[p] δ := ⟨L.U, L.neat, ⟨⟨fun u => M.val * L.σ u * M⁻¹.val, by rw [map_one, mul_one, M.mul_inv]⟩, fun u v => by
    simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]⟩⟩
  let a := M⁻¹.val.vecMulLinear.toAddMonoidHom
  let b := M.val.vecMulLinear.toAddMonoidHom
  have ab (x : δ → ℂ_[p]) : x ᵥ* M.val ᵥ* M⁻¹.val = x := by rw [vecMul_vecMul, M.mul_inv, vecMul_one]
  have ha : Maps L L' a := fun u => ⟨u.2, fun x => by
    change x ᵥ* L.σ u ᵥ* M⁻¹.val = x ᵥ* M⁻¹.val ᵥ* (M.val * L.σ u * M⁻¹.val)
    simp only [vecMul_vecMul, mul_assoc, Units.inv_mul_cancel_left]⟩
  have hb : Maps L' L b := fun u => ⟨u.2, fun x => by
    change x ᵥ* (M.val * L.σ u * M⁻¹.val) ᵥ* M.val = x ᵥ* M.val ᵥ* L.σ u
    simp only [vecMul_vecMul, Units.inv_mul_cancel_right]⟩
  obtain ⟨ℓ, θ, z, hθ, ex, one, kill⟩ := exists_integral C (L := L') int (ha.isCo cl.mem) (by rw [cob_mp, cl.closed, map_zero]) fun h => ne <| by
    convert hb.exact h using 1
    funext s g
    change _ = η s g ᵥ* M⁻¹.val ᵥ* M.val
    rw [vecMul_vecMul, M.inv_mul, vecMul_one]
  have lin {c} (h : c ∈ C.Br) (x) : ℓ (c * x) = c * ℓ x := ℓ.map_smul ⟨c, h⟩ x
  let l := ℓ.toAddMonoidHom.compLeft δ
  have hl : Maps L' L' l := fun u => ⟨u.2, fun x => funext fun j => (map_sum ℓ _ _).trans (Finset.sum_congr rfl fun i _ =>
    (congrArg ℓ (mul_comm _ _)).trans ((lin (int u i j) _).trans (mul_comm _ _)))⟩
  let η' := mp b (mp l (mp a η))
  let θ' : AdelicCochain K N ℂ_[p] δ := fun s => if s.length = low K N + 1 then mp b θ s else 0
  have e₁ : Exact L.IsCo (mp b θ - η') := by rw [← map_sub]; exact hb.exact ex
  have e₂ : Exact L.IsCo (θ' - η') := by
    convert exact_trunc (low K N) e₁ using 1
    funext s g
    by_cases h : s.length = low K N + 1
    exacts [by simp [θ', h], by simp [θ', η', h, cl.deg s h]]
  refine ⟨θ', z, ⟨?_, fun s h => if_neg h, ?_, eig.mono fun w h ϖ hϖ j hj => ⟨1, ?_⟩⟩, fun x => ?_, fun ξ c h => ?_⟩
  · obtain ⟨ξ, c, e⟩ := e₂
    have d : L.IsCo η' := hb.isCo (hl.isCo (ha.isCo cl.mem))
    rw [← eq_sub_iff_add_eq.1 e]
    refine ⟨by simp [d.nil], fun γ s g => ?_, fun u s g => ?_⟩
    · simp only [Pi.add_apply, d.left, Z.K.cob_apply, Z.K.cob_map, c.left]
    · simp only [Pi.add_apply, d.right, Z.K.cob_apply, c.right, add_vecMul, Slant.cob_vec]
  · obtain ⟨ξ, c, e⟩ := e₂
    have d : cob η' = 0 := by simp only [η', cob_mp, cl.closed, map_zero]
    rw [← eq_sub_iff_add_eq.1 e]
    exact funext fun s => Z.K.cob_add.trans (by rw [d, Z.K.cob_cob, zero_add])
  · obtain ⟨m, e⟩ := h.2 ϖ hϖ j hj
    rw [Function.iterate_one, Cl.sph_eq, ← sub_add_cancel θ' η', map_add]
    refine (Cl.exacts L).add_mem (exact_heckeOperator std h.1 _ _ e₂) (cast (congrArg (Exact L.IsCo) ?_) (hb.exact (hl.exact (ha.exact e))))
    have sa (c : ℂ_[p]) x : a (c • x) = c • a x := smul_vecMul _ _ _
    have sb (c : ℂ_[p]) x : b (c • x) = c • b x := smul_vecMul _ _ _
    have sl x : l (eigen w (H w) j • x) = eigen w (H w) j • l x := funext fun _ => lin m _
    funext s g
    simp only [Cl.sph_eq, Cl.heckeOperator_apply₂, mp_apply, η', map_sub, map_sum, sa, sb, sl]
  · change (θ' x.1 x.2.1 ᵥ* _) _ ∈ _
    dsimp only [θ']; split_ifs
    · exact (congrFun (ab (θ x.1 x.2.1)) x.2.2).symm.subst (hθ _ _ _)
    · simp
  · have := kill _ (ha.exact ((Cl.exacts L).add_mem h ((Cl.exacts L).smul_mem c ((Cl.exacts L).sub_mem e₂ e₁))))
    rw [sub_sub_sub_cancel_right, smul_sub, sub_add_sub_cancel] at this
    change ∑ x ∈ z.support, z x * cochainCoordinate M⁻¹.val x (ξ - c • mp b θ) = 0 at this
    have e x : cochainCoordinate M⁻¹.val x (mp b θ) = θ x.1 x.2.1 x.2.2 := congrFun (ab _) _
    simp only [map_sub, map_smul, mul_sub, e, mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum] at this
    exact (sub_eq_zero.1 this).trans ((congrArg (c * ·) one).trans (mul_one c))

variable (S) (V : OpenSubgroup (FiniteAdeles₈ K)ˣ) {A : Type}

def IsInt (G : ((FiniteAdeles₈ K)ˣ → ℂ_[p]) → (A → Matrix δ δ ℂ_[p]) → ℂ_[p]) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (j : I → δ × δ) (g : I → (FiniteAdeles₈ K)ˣ) (x : I → A → C.Br), ∀ f t, (∀ u ∈ V, ∀ y, f (y * part S u) = f y) →
    Tendsto t cofinite (𝓝 0) → G f t = ∑ i, f (g i) * ∑' α, x i α * (M.val * t α * M⁻¹.val) (j i).1 (j i).2

variable {C M S V} in
theorem IsInt.sum {J : Type} {G : J → ((FiniteAdeles₈ K)ˣ → ℂ_[p]) → (A → Matrix δ δ ℂ_[p]) → ℂ_[p]} (T : Finset J) (c : J → C.Br) (h : ∀ i, IsInt S C M V (G i)) :
    IsInt S C M V fun f t => ∑ i ∈ T, c i * G i f t := by
  choose I _ j g x h using h
  refine ⟨Σ i : T, I i, inferInstance, fun i => j _ i.2, fun i => g _ i.2, fun i α => c i.1 * x _ i.2 α, fun f t a b => ?_⟩
  rw [Fintype.sum_sigma]
  refine (Finset.sum_coe_sort _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [h _ f t a b, Finset.mul_sum, Subring.coe_mul, mul_assoc, tsum_mul_left]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem tsum_conj {I : Type} [Fintype I] (c : I → ℂ_[p]) (m : I → A → C.Br) {t : A → Matrix δ δ ℂ_[p]} (ht : Tendsto t cofinite (𝓝 0))
    (M M' : Matrix δ δ ℂ_[p]) (i j) : (M * (∑' α, (∑ r, c r * (m r α).1) • t α) * M') i j = ∑ r, c r * ∑' α, (m r α).1 * (M * t α * M') i j := by
  have s r : Summable fun α => (m r α).1 • t α := Pi.summable.2 fun i => Pi.summable.2 fun j =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (a := fun α => ‖t α i j‖)
      (fun α => (norm_mul (m r α).1 (t α i j)).trans_le (mul_le_of_le_one_left (norm_nonneg _) ((C.unramifiedCompositumRing_dvd_iff.1 (one_dvd (m r α))).trans_eq norm_one)))
      (tendsto_norm_zero.comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht i) j))
  simp only [Finset.sum_smul, mul_smul]
  rw [(hasSum_sum fun r _ => (s r).hasSum.const_smul (c r)).tsum_eq, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := (Pi.hasSum.1 (Pi.hasSum.1 (((s r).hasSum.mul_left M).mul_right M') i) j).tsum_eq
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this ⊢
  rw [this]

variable {S} {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) {𝔠 : Cut p} {φ : AdelicMatrix K N → Witt p}

theorem isInt_ker (h : IsReg 𝔠 S φ) (τ a a' i j) :
    IsInt S C M V fun f t => (M.val * Z.ker 𝔠 S f (Subtype.val ∘ φ) t τ a a' * M⁻¹.val) i j := by
  obtain ⟨n, y, m, e⟩ := Z.exists_coef_eq h V a a'
  let x i α : C.Br := ⟨_, witt_le C (m i τ α).2⟩
  refine ⟨Fin n, inferInstance, fun _ => (i, j), y, x, fun f t hf ht => ?_⟩
  have e α : Z.coef 𝔠 S f (Subtype.val ∘ φ) τ a a' α = ∑ i, f (y i) * (x i α).1 := e ℂ_[p] (Algebra.ofId _ _) f hf τ α
  simp only [Zeta.ker, e]
  exact tsum_conj C _ x ht _ _ i j

theorem isInt_op (h : IsReg 𝔠 S φ) (hθ : ∀ x, cochainCoordinate M⁻¹.val x θ ∈ C.Br) (U x) :
    IsInt S C M V fun f t => cochainCoordinate M⁻¹.val x (Z.op 𝔠 S f (Subtype.val ∘ φ) t U θ) := by
  obtain ⟨n, m, s, τ, a, -, e⟩ := exists_cap_eq (Z.fund U) x.1
  convert IsInt.sum .univ (fun r => m r) fun r => IsInt.sum .univ (fun i => ⟨_, hθ (s r, a r, i)⟩) fun i =>
    isInt_ker C M V Z h (τ r) x.2.1 (a r) i x.2.2 using 3 with f t
  change (cap _ _ θ _ _ ᵥ* _) _ = ∑ r, (m r : ℂ_[p]) * (θ (s r) (a r) ᵥ* M⁻¹.val ᵥ* (M.val * Z.ker 𝔠 S f (Subtype.val ∘ φ) t (τ r) x.2.1 (a r) * M⁻¹.val)) x.2.2
  simp only [e, sum_vecMul, smul_vecMul, vecMul_vecMul, mul_assoc, Units.inv_mul_cancel_left, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul]

omit M V in
theorem natCast_inv_mem_of_not_dvd₂ {n : ℕ} (h : ¬ p ∣ n) : (n : ℂ_[p])⁻¹ ∈ C.Br := by
  obtain ⟨x, e⟩ := (isUnit_witt h).exists_right_inv
  rw [inv_eq_of_mul_eq_one_right (a := (n : ℂ_[p])) (congrArg Subtype.val e)]; exact witt_le C x.2

omit M V in
theorem eigen_mem {w : RamanujanSelberg.Pl K} (hw : w ∈ tame p K) {H : Polynomial ℂ_[p]} {j} (h : H.coeff j ∈ C.Br) : eigen w H j ∈ C.Br := by
  rw [eigen, div_eq_mul_inv, ← inv_pow]
  exact C.Br.mul_mem (C.Br.mul_mem (C.Br.pow_mem (C.Br.neg_mem C.Br.one_mem) _) h) (C.Br.pow_mem (natCast_inv_mem_of_not_dvd₂ C (CentralCharacterReciprocity.not_dvd_norm hw)) _)

theorem exists_isInt {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {T : Set (RamanujanSelberg.Pl K)} (fin : T.Finite) (std : (X.level 𝒱 hU 1).IsStd p T 1)
    (M : (Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p])ˣ) (lat : ∀ u ∈ U, ∀ i j, (M.val * X.rep 𝒱 u * M⁻¹.val) i j ∈ C.Br)
    {f : ArtinSoluble.Z.Form} (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt) (rat : ∀ᶠ w in cofinite, ∀ i, Q.ι ((eulerAt K f w).coeff i) ∈ C.Br)
    {η} (cl : IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η) (ne : ¬ Exact (X.level 𝒱 hU 1).IsCo η)
    (h : IsReg 𝔠 S φ) :
    (∀ z, IsCentral (K := K) Q.ι f z → ∀ y, (z y : ℂ_[p]) ∈ C.Br) ∧ ∃ G, IsInt S C M V G ∧ ∀ χ t (c : ℂ_[p]),
      (∀ θ, IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) θ → Exact (X.level 𝒱 hU 1).IsCo (Z.op 𝔠 S χ (Subtype.val ∘ φ) t U θ - c • θ)) → G χ t = c := by
  have := X.totallyComplex
  obtain ⟨θ, z, c, hθ, e⟩ := exists_cycle C M std (fun u => by
    rw [show (X.level 𝒱 hU 1).σ u = X.rep 𝒱 u from one_smul ℂ_[p] _]; exact lat u u.2) cl ne <| by
    filter_upwards [rat, fin.eventually_cofinite_notMem, mem_cofinite.2 (X.range_place ▸ Set.finite_range _ : (tame p K)ᶜ.Finite)] with w r a b
    have e j : eigen w ((eulerAt K f w).map Q.ι) j = Q.ι (eigen w (eulerAt K f w) j) := by simp [eigen]
    refine ⟨⟨b, a⟩, fun ϖ hϖ j hj => ⟨?_, by rw [e]; exact X.sph_class (U := U) (hU := hU) (ϰ := 1) wt std cl ⟨b, a⟩ hϖ hj⟩⟩
    exact eigen_mem C b (by rw [Polynomial.coeff_map]; exact r j)
  have G := IsInt.sum z.support z (isInt_op C M V Z h hθ U)
  refine ⟨fun ω hω y => ?_, _, G, fun χ t a k => e _ _ (k θ c)⟩
  obtain ⟨ω', hω', k⟩ := X.exists_central wt
  rw [hω.unique hω', ← e _ _ (k U hU 1 (.const _) θ c y)]
  refine C.Br.sum_mem fun x _ => C.Br.mul_mem (z x).2 ?_
  simp only [cochainCoordinate, LinearMap.coe_mk, AddHom.coe_mk, Prod.forall] at hθ ⊢
  apply hθ

end ArtinSoluble.L.Op.SingleFormEigenvalue
