import Gln.GaussianModel.Cohomology.State.NearlyRegular
import Gln.GaussianModel.Cohomology.State.Limit
import Gln.GaussianModel.Cohomology.State.CommutingRepresentations
import Gln.GaussianModel.Cohomology.State.Window

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Formula Angles Filter Topology Window
variable {J : Type*} {k R N : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Norm N] [Neumann N] {r L m n : ℕ} (K : GenericBundleRepresentationTester k R r L) (γ : Fin m → Laurent.Sym) (T : Set Site)

abbrev Probe.map {F C C' : Type} (A : Probe F C) (f : C → C') : Probe F C' := ⟨A.coef, f ∘ A.op⟩

theorem Probe.rank_map {F C C' : Type} (A : Probe F C) (f : C → C') (c : F → R) (α : C' → R) : (A.map f).rank c α = A.rank c fun b => α (f b) := by
  unfold rank; exact congrArg mrank rfl

theorem exists_descend {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {π : A →ₐ[k] B} (s : Function.Surjective π) (ρ : A →ₐ[k] R)
    (h : ∀ a, π a = 0 → ρ a = 0) : ∃ σ : B →ₐ[k] R, ∀ a, σ (π a) = ρ a :=
  have e := π.toRingHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨ρ.toRingHom, h⟩
  ⟨⟨_, fun c => by rw [← π.commutes, ← ρ.commutes]; exact e _⟩, e⟩

variable (k) in
@[simps] def copy (g : Laurent.Sym) : R →ₐ[k] R := { MulSemiringAction.toRingHom _ R g with toFun := (g • ·), commutes' := RamanujanBound.smul_algebraMap g }

abbrev allHoms : Subalgebra k R := homAlg k ((⋃ i, γ i '' K.S) ∪ T) fun a : Fin m × K.J => γ a.1 • K.z a.2

def Degenerates (Ω : R → N) : Prop := ∀ {κ : Type} [Finite κ] {μ ν : κ → Type} [∀ a, Fintype (μ a)] [∀ a, Fintype (ν a)] (f : ∀ a, Matrix (μ a) (ν a) R),
  (∀ a i j, f a i j ∈ allHoms K γ T) → ∀ ε > 0, ∃ (c : ℝ) (U V : Submodule R R) (p q : R), 0 < c ∧ Presents U V p q ∧ Lies Tᶜ (p, q) ∧
    IsFormula (ratWords ((⋃ i, γ i '' K.S) ∪ T) fun a : Fin m × K.J => γ a.1 • K.z a.2) U V ∧
    (∀ i, IsFormula (ratWords (γ i '' K.S) (γ i • K.z)) U V ∧ Moderate (ratWords (γ i '' K.S) (γ i • K.z)) (γ i • K.pos) (γ i • K.neg) 6 (ε / c) U V) ∧
    |c * ‖p * q‖ - ‖Ω 1‖| ≤ ε ∧ ∀ a, c * mrank ((f a).map (p * · * q)) ≤ mrank ((f a).map Ω) + ε

variable {K γ T} {Ω : R → N} (apart : Pairwise fun i j => Disjoint (γ i '' K.S) (γ j '' K.S))

theorem lies_z (j) : Lies K.S (K.z j) := (lies_prod.1 K.rep.lies).1.apply j

include apart

theorem copy_mem (i) {f} (h : f ∈ homAlg k K.S K.z) : γ i • f ∈ allHoms K γ T :=
  mem_homAlg.2 ⟨(Lies.image h.1 _).mono fun _ m => .inl (Set.mem_iUnion_of_mem i m), fun ⟨l, j⟩ => by
    obtain rfl | n := eq_or_ne l i
    exacts [((mem_homAlg.1 h).2 j).map (copy k (γ l)), (((lies_z j).image _).apart (Lies.image h.1 _) (apart n)).commute]⟩

theorem Degenerates.exists_net (h : Degenerates K γ T Ω) (ob : ∀ i, Obeys K n fun f => Ω (γ i • f)) (long : n < L) :
    ∃ (ι : Type) (U : Ultrafilter ι) (c : ι → ℝ) (p q : ι → R), (∀ x, 0 < c x) ∧ (∀ x, Lies Tᶜ (p x, q x)) ∧
      (∀ x, ∀ f ∈ allHoms K γ T, ∀ g ∈ allHoms K γ T, p x * (f * g) * q x = p x * f * q x * (p x * g * q x)) ∧
      Tendsto (fun x => c x * ‖p x * q x‖) U (𝓝 ‖Ω 1‖) ∧
      (∀ {μ ν : Type} [Fintype μ] [Fintype ν] (F : Matrix μ ν R), (∀ a b, F a b ∈ allHoms K γ T) → LimsupLE U (fun x => c x * mrank (F.map (p x * · * q x))) (mrank (F.map Ω))) ∧
      ∀ i, ∀ a < n, ∀ j, LimsupLE U (fun x => c x * defectAt (fun f => p x * γ i • f * q x) K.e K.x a j) 0 := by
  classical
  let M := Σ μ ν : ℕ, {F : Matrix (Fin μ) (Fin ν) R // ∀ a b, F a b ∈ allHoms K γ T}
  choose c U V p q pos pres lies fo each dim rank using fun x : Finset M × ℕ => h (fun F : x.1 => F.1.2.2.1) (fun F => F.1.2.2.2) (1 / (x.2 + 1)) (by positivity)
  obtain ⟨l, le⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset M × ℕ))
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left le)
  replace dim : Tendsto (fun x => c x * ‖p x * q x‖) l (𝓝 ‖Ω 1‖) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) dim small)
  replace rank {μ ν : Type} [Fintype μ] [Fintype ν] (F : Matrix μ ν R) (h : ∀ a b, F a b ∈ allHoms K γ T) :
      LimsupLE l (fun x => c x * mrank (F.map (p x * · * q x))) (mrank (F.map Ω)) := fun ε ep => by
    let G : M := ⟨_, _, F.submatrix (Fintype.equivFin μ).symm (Fintype.equivFin ν).symm, fun _ _ => h ..⟩
    filter_upwards [small.eventually_le_const ep, (tendsto_fst.mono_left le).eventually_ge_atTop {G}] with x a b
    have := (rank x ⟨G, by simpa using b⟩).trans (add_le_add le_rfl a)
    simpa only [G, ← Matrix.submatrix_map, mrank_submatrix] using this
  refine ⟨_, l, c, p, q, pos, lies, fun x f a g b => ((pres x).mul (keeps_of_hom a (fo x).top) (keeps_of_hom b (fo x).bot)).symm, dim, rank, fun i a lt j => ?_⟩
  let g := MulSemiringAction.toRingHom _ R (γ i)⁻¹
  have e (x f) : g (p x) * f * g (q x) = g (p x * γ i • f * q x) := by simp [g]
  have := (ob i).near long (l := l) (p := fun x => g (p x)) (q := fun x => g (q x)) pos (by simpa only [← map_mul, Neumann.norm_map g, smul_one]) (fun ε ep => ?_) (fun F h => ?_) lt j
  · simpa only [defectAt, e, defect_map] using this
  · filter_upwards [small.eventually_le_const ep] with x le
    obtain ⟨a, b⟩ := formula_copy _ (each x i).1 (each x i).2
    have := div_le_div_of_nonneg_right le (pos x).le
    exact ⟨_, _, (pres x).along g, a, fun W d u v => (b W d u v).imp (·.trans (add_le_add le_rfl this)) (·.trans (add_le_add le_rfl this))⟩
  · refine (rank (F.map (γ i • ·)) fun _ _ => copy_mem apart i (h ..)).mono (fun x => ?_) le_rfl
    rw [← mrank_map ((F.map _).map _) g]; simp only [e]; rfl

variable {X : RamanujanBound.Variety k} [X.Projective] {S : X.System (Fin (r + 1))} {α : Ray.Alg (coords k (Fin (r + 1))) n →ₗ[k] R}

omit apart in
theorem Truncates.defect (tr : Truncates K.e K.x α) (ω : R → N) {g j : ℕ} (l : g + (r + 1) < n) (l' : j ≤ r + 1) :
    rayDefect _ n (fun b => ω (α b)) (g + j) j = defectAt ω K.e K.x (g + j) j := by
  have (a : ℕ) (p : 0 < a) (l : a < n) (s) : α ((Ray.univ _ n).e a * (Ray.univ _ n).x (.X s)) = K.e a * K.x s := by
    rw [tr.mul, tr.map_e (by grind), tr.map_x, tr.one, ← mul_assoc, ← mul_assoc, K.homs.idem.mul_sum_of_mem (by grind), K.homs.next, mul_assoc,
      K.homs.idem.mul_sum_of_mem (by grind)]
  rw [rayDefect, defectAt, tr.map_e (by grind)]
  exact defect_congr j (fun _ => funext fun s => by rw [this _ (by omega) (by omega)]) fun h => funext fun s => by rw [this _ (by omega) (by simp at h; omega)]

theorem Degenerates.rank_prod_le_mrank [Saturated R] (h : Degenerates K γ T Ω) (dT : ∀ i, Disjoint (γ i '' K.S) T) (ob : ∀ i, Obeys K n fun f => Ω (γ i • f)) (lt : n < L)
    (long : Long S n) (tr : Truncates K.e K.x α) (ker : ∀ i b, toAlg S n b = 0 → Ω (γ i • α b) = 0) {t : ℝ} (tp : 0 < t) (up : ‖Ω (orderedProd (γ · • α 1))‖ = t)
    (down : ‖Ω (1 - orderedProd (γ · • α 1))‖ = ‖Ω 1‖ - t) [Finite J] (A : J → Probe R (Fin m → Ray.Alg (coords k (Fin (r + 1))) n))
    (off : ∀ j s a b, Lies T ((A j).coef s a b)) :
    ∃ ρ : Fin m → Ray.Alg S n →ₐ[k] R, (Pairwise fun i j => ∀ a b, Commute (ρ i a) (ρ j b)) ∧ (∀ i, long.window.Regular (ρ i) 1) ∧
      ∀ j, t * (A j).rank id (fun b => orderedProd fun i => ρ i (toAlg S n (b i))) ≤ mrank (((A j).mat id fun b => orderedProd fun i => γ i • α (b i)).map Ω) := by
  obtain ⟨ι, U, c, p, q, pos, lies, mul, dim, rank, near⟩ := Degenerates.exists_net apart h ob lt
  have norm {f} (m : f ∈ allHoms K γ T) : LimsupLE U (fun x => c x * ‖p x * f * q x‖) ‖Ω f‖ := by
    simpa [mrank_unique] using rank (.of fun _ _ : Unit => f) fun _ _ => m
  have hom := tr.induction _ (e_mem K) (x_mem K)
  obtain ⟨β, eβ⟩ : ∃ β : Fin m → _ →ₗ[k] R, ∀ i b, γ i • α b = β i b := ⟨fun i => (copy k (γ i)).toLinearMap ∘ₗ α, fun _ _ => rfl⟩
  have βm (i a b) : β i (a * b) = β i a * β i b := by simp only [← eβ, tr.mul, smul_mul']
  have βl (i b) : Lies (γ i '' K.S) (β i b) := eβ i b ▸ Lies.image (hom b).1 _
  have βc : Pairwise fun i j => ∀ a b, Commute (β i a) (β j b) := fun i j n a b => ((βl ..).apart (βl ..) (apart n)).commute
  have βh (i b) : β i b ∈ allHoms K γ T := eβ i b ▸ copy_mem apart i (hom b)
  have jh := joint_mem βh
  simp only [eβ, ← joint_one, ← joint_tprod] at up down ker ⊢
  obtain ⟨τ, eτ⟩ : ∃ τ : ι → _ →ₗ[k] R, ∀ x b, τ x b = p x * joint β b * q x := ⟨fun x => .mulRight k (q x) ∘ₗ .mulLeft k (p x) ∘ₗ joint β, fun _ _ => rfl⟩
  have τm (x a b) : τ x (a * b) = τ x a * τ x b := by simp only [eτ, joint_mul βm βc, mul _ _ (jh a) _ (jh b)]
  obtain ⟨F, _, lim⟩ := exists_limit (U := U) (r := c) τm tp <| tendsto_order.2 ⟨fun a l => by
    filter_upwards [((norm (sub_mem (one_mem _) (jh 1))).add (.of_tendsto dim.neg)) _ (half_pos (sub_pos.2 l))] with x e
    have := norm_add_le (p x * joint β 1 * q x) (p x * (1 - joint β 1) * q x)
    rw [← add_mul, ← mul_add, add_sub_cancel, mul_one] at this
    rw [eτ]; nlinarith [pos x], fun a l => (norm (jh 1) _ (half_pos (sub_pos.2 l))).mono fun x e => by rw [eτ]; linarith⟩
  have mat {μ ν : Type} [Fintype μ] [Fintype ν] (D : Matrix μ ν _) : ∀ᶠ ρ : _ →ₐ[k] R in F, Tendsto (fun x => c x * mrank (D.map (τ x))) U (𝓝 (t * mrank (D.map ρ))) := by
    obtain ⟨A, e⟩ := Probe.exists_matrix (R := R) D
    simpa only [e] using lim A
  have elt (b) : ∀ᶠ ρ : _ →ₐ[k] R in F, Tendsto (fun x => c x * ‖τ x b‖) U (𝓝 (t * ‖ρ b‖)) := by
    simpa only [mrank_unique, Matrix.map_apply, Matrix.of_apply] using mat (.of fun _ _ : Unit => b)
  let s := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin m => Ray.Alg (coords k (Fin (r + 1))) n)
  have τs (x i b) : τ x (s i b) = p x * β i b * q x * τ x 1 := by rw [eτ, eτ, joint_single βm βc, mul _ _ (βh ..) _ (jh _)]
  have eqn (i) : ∀ᶠ ρ : _ →ₐ[k] R in F, ∀ b, toAlg S n b = 0 → ρ (s i b) = 0 := by
    obtain ⟨G, e⟩ := IsNoetherian.noetherian (toAlg S n).toLinearMap.ker
    filter_upwards [(eventually_all_finset G).2 fun b _ => elt (s i b)] with ρ l
    refine e.ge.trans (Submodule.span_le (p := (ρ.comp (s i)).toLinearMap.ker).2 fun b m => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (LimsupLE.le ?_ (l b m)) tp))
    exact (norm (βh i b)).mono (fun x => mul_le_mul_of_nonneg_left (τs x i b ▸ rank_mul_le_left ..) (pos x).le) (by simp [ker i b (e.le (Submodule.subset_span m))])
  have reg (i) (a : Fin n) (j : Fin (r + 2)) : ∀ᶠ ρ : _ →ₐ[k] R in F, a + (r + 1) < n → rayDefect _ n (fun b => ρ (s i b)) (a + j) j ≤ 0 := by
    let u := Ray.univ (coords k (Fin (r + 1))) n
    filter_upwards [elt (s i (u.e (a + j + 1 : ℕ))), mat (linear (into j) fun l => s i (u.e (a + j : ℕ) * u.x (.X l))),
      mat (linear (outOf j) fun l => s i (u.e (a + j + 1 : ℕ) * u.x (.X l)))] with ρ l₁ l₂ l₃ le
    have : Tendsto (fun x => c x * rayDefect _ n (fun b => τ x (s i b)) (a + j) j) U (𝓝 (t * rayDefect _ n (fun b => ρ (s i b)) (a + j) j)) := by
      simpa only [linear_map, rayDefect, defectAt, defect, mul_sub, mul_left_comm _ (Fintype.card _ : ℝ)] using
        ((l₁.const_mul (Fintype.card (Wedge (Fin (r + 1)) j) : ℝ)).sub l₂).sub l₃
    refine nonpos_of_mul_nonpos_right (((near i (a + j) (by omega) j).mono (fun x => mul_le_mul_of_nonneg_left ?_ (pos x).le) le_rfl).le this) tp
    have comm (b) : Commute (τ x 1) (p x * β i b * q x) := by
      rw [Commute, SemiconjBy, eτ, ← mul _ _ (βh ..) _ (jh _), ← mul _ _ (jh _) _ (βh ..), (commute_joint βm βc i b).eq]
    rw [← tr.defect _ le (by omega)]
    simp only [τs, eβ]
    exact (step_ray (ω := fun b => p x * β i b * q x) (fun _ _ => by rw [βm, mul _ _ (βh ..) _ (βh ..)]) _).defect_mul_le j (by rw [← τm, mul_one]) (comm _) fun _ => comm _
  obtain ⟨ρ, eqn, reg, probe⟩ := ((eventually_all.2 eqn).and ((eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 (reg i a)).and
    (eventually_all.2 fun j => lim ((A j).map (PiTensorProduct.tprod k))))).exists
  have (i : Fin m) : ∃ σ : Ray.Alg S n →ₐ[k] R, ∀ b, σ (toAlg S n b) = ρ (s i b) := exists_descend (toAlg_surjective S) (ρ.comp (s i)) (eqn i)
  choose σ eσ using this
  refine ⟨σ, fun i j n => (toAlg_surjective S).forall₂.2 fun a b => ?_, fun i => regular_of_defect long fun a j l l' => ?_, fun j => ?_⟩
  · rw [eσ, eσ]; exact (Pi.mulSingle_commute (f := fun _ => Ray.Alg _ _) n a b).tprod.map ρ
  · rw [Fintype.card_fin] at l l'
    simpa only [rayDefect, defectAt, ← eσ, map_mul (toAlg S n), toAlg_e, toAlg_x] using reg i ⟨a, by omega⟩ ⟨j, by omega⟩ l
  have e (b : Fin m → _) : (orderedProd fun i => σ i (toAlg S n (b i))) = ρ (PiTensorProduct.tprod k b) := by simp only [eσ, ← map_lprod, s, orderedProd_singleAlgHom]
  have away (b) : Lies Tᶜ (joint β b) := joint_mem (H := lyingAlg k R Tᶜ) (fun i b => (βl i b).mono (dT i).subset_compl_right) b
  simp only [e, ← Probe.rank_map _ (PiTensorProduct.tprod k)]
  have mem (s a b) : (A j).coef s a b ∈ allHoms K γ T :=
    mem_homAlg.2 ⟨(off j s a b).mono Set.subset_union_right, fun z => (((lies_z _).image _).apart (off ..) (dT _)).commute⟩
  refine ((rank ((A j).mat id fun b => joint β (PiTensorProduct.tprod k b)) fun a b => by
    rw [Probe.mat, Matrix.of_apply]; exact sum_mem fun s _ => mul_mem (mem ..) (jh _)).mono (fun x => ?_) le_rfl).le (probe j)
  obtain ⟨lp, lq⟩ := lies_prod.1 (lies x)
  rw [Probe.rank_map, ← (A j).mrank_eq (c := id) 1 (by simpa using off j) fun s => eτ .. ▸ (lying R _).mul_mem (mul_mem lp (away _)) lq]
  refine (congrArg (c x * mrank ·) (Matrix.ext fun a b => ?_)).le
  simp only [Probe.mat, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, eτ, mul_assoc, id, one_smul, (Apart.commute ⟨T, off j _ a b, lp⟩).left_comm]

end GaussianCohomology.State
