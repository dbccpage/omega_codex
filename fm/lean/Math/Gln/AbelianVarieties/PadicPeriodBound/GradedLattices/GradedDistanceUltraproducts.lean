import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Existence

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open Gr FiniteLengthSystem PP Tower Tower.Sight WF
namespace Ov

section
variable {L : Type u} {L' : Type v} [RkLat L] [RkLat L']
theorem mass_eq_of_valuedMap (e : LengthPreservingMonotoneMap L L') : mass L' = mass L := (congrArg val e.ht.symm).trans (e.hv ⊤)
theorem valuedMap_bot (e : LengthPreservingMonotoneMap L L') : e.f ⊥ = ⊥ := RkLat.eq_bot_of_val (by rw [e.hv, RkLat.val_bot])
theorem valuedMap_isChain (e : LengthPreservingMonotoneMap L L') {c : ℕ → L} {n} (h : Chn c n) : Chn (fun b => e.f (c b)) n :=
  ⟨fun _ _ l => e.f.monotone (h.1 l), by beta_reduce; rw [h.2.1, e.ht], by beta_reduce; rw [h.2.2, valuedMap_bot]⟩
theorem graded_join_term_map_of_scaling (f : L → L') (s : ℝ) (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hv : ∀ x, val (f x) = s * val x) (c : ℕ → L) (n x y) : jt (fun b => f (c b)) n (f x) (f y) = s * jt c n x y := by
  simp only [jt, Finset.mul_sum, ← hi, ← hs, hv, mul_sub]
variable {N : Type} [RkLat N] {K : Sublattice N}
theorem cl_join (F : LengthPreservingMonotoneMap N L) (F' : LengthPreservingMonotoneMap N L') (w w') (h : ∀ x ∈ K, val (F.f x ⊔ w) ≤ val (F'.f x ⊔ w')) {x}
    (hx : x ∈ ValLat.cl (K : Set N)) : val (F.f x ⊔ w) ≤ val (F'.f x ⊔ w') := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, d⟩ := hx (ε / 2) (by positivity)
  have h₁ := abs_le.1 ((ValLat.abs_val_sub_le _ _).trans ((ValLat.d1_sup_le _ _ w).trans (ValLat.d1_map_le F.f.monotone F.hv x a)))
  have h₂ := abs_le.1 ((ValLat.abs_val_sub_le _ _).trans ((ValLat.d1_sup_le _ _ w').trans (ValLat.d1_map_le F'.f.monotone F'.hv x a)))
  linarith [h a ha, h₁.2, h₂.1]
theorem dist_le (hJ : JoinProperty.{u, v}) (F : LengthPreservingMonotoneMap N L) (F' : LengthPreservingMonotoneMap N L')
    (h : ∀ x ∈ K, ∀ y ∈ K, val (F.f x ⊔ F.f y) ≤ val (F'.f x ⊔ F'.f y)) {x y} (hx : x ∈ St K) (hy : y ∈ St K) :
    dist (F.fil x) (F.fil y) ≤ dist (F'.fil x) (F'.fil y) :=
  hJ _ _ _ _ ((mass_eq_of_valuedMap F).trans (mass_eq_of_valuedMap F').symm) (fun _ => (F.hv _).trans (F'.hv _).symm)
    (fun _ => (F.hv _).trans (F'.hv _).symm) fun a b => cl_join F F' _ _ (fun x hx => by
      rw [sup_comm, sup_comm (F'.f x)]
      exact cl_join F F' _ _ (fun y hy => h y hy x hx) (hy b)) (hx a)
end

theorem gradedDist_eq_dist_of_join (hJ : JoinProperty.{0, 0}) {L : Type} [RkLat L] {c : ℕ → L} {n} (g : Grd c n) (x y) :
    dG c n x y = dist (g.e.fil x) (g.e.fil y) := by
  have k : ∀ g g' : Grd c n, dist (g.e.fil x) (g.e.fil y) ≤ dist (g'.e.fil x) (g'.e.fil y) := fun g g' =>
    hJ _ _ _ _ ((mass_eq_of_valuedMap g.e).trans (mass_eq_of_valuedMap g'.e).symm) (fun _ => (g.e.hv _).trans (g'.e.hv _).symm)
      (fun _ => (g.e.hv _).trans (g'.e.hv _).symm) fun a b => ((g.joint _ _).trans (g'.joint _ _).symm).le
  rw [dG, dif_pos ⟨g⟩]
  exact le_antisymm (k _ _) (k _ _)
section
variable {L P : Type} [RkLat L] [Fintype P] [Nonempty P]
theorem gradedJoinVal_uniformFamily (c : ℕ → L) (n) (x y : FamT (weightAux P) P L) :
    jt (L := FamT (weightAux P) P L) (fun b _ => c b) n x y = (weightAux P).1 * ∑ p, jt c n (x p) (y p) := by
  simp only [jt]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => FamT.val_sub _ _
theorem gradedDist_uniformFamily (hG : GrdLaws) (hJ : JoinProperty.{0, 0}) {c : ℕ → L} {n} (h : Chn c n) (x y : P → Fil L) :
    dG (L := FamT (weightAux P) P L) (fun b _ => c b) n (FamT.toFil _ x) (FamT.toFil _ y) ^ 2 =
      (weightAux P).1 * ∑ p, dG c n (x p) (y p) ^ 2 := by
  obtain ⟨g⟩ := hG.ex c n h
  let g' : Grd (L := FamT (weightAux P) P L) (fun b _ => c b) n :=
    { G := FamT (weightAux P) P g.G
      e := famV (P := fun _ => P) (T := fun _ => L) (T' := fun _ => g.G) (fun _ _ => g.e) 0
      joint := fun x y => by
        rw [gradedJoinVal_uniformFamily, FamT.val_def]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => g.joint _ _) }
  simp only [gradedDist_eq_dist_of_join hJ g]
  rw [gradedDist_eq_dist_of_join hJ g', ← FamT.dist_toFil]
  rfl
end

section
variable {𝒰 : Ultrafilter ℕ} {T : ℕ → Type} [∀ j, RkLat (T j)] {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 T N)
theorem exists_gradedDist_ultralimit (hG : GrdLaws) (hJ : JoinProperty.{0, 0}) (c : ∀ j, ℕ → T j) (n : ℕ → ℕ) (h : ∀ j, Chn (c j) (n j)) :
    ∃ (G : Type) (_ : RkLat G) (g : LengthPreservingMonotoneMap N G),
    (∀ x y, Tendsto (fun j => jt (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (val (g.f (U.cls x) ⊔ g.f (U.cls y))))) ∧
    ∀ x y, Fil.UniformlySquareIntegrable 𝒰 x → Fil.UniformlySquareIntegrable 𝒰 y →
      Tendsto (fun j => dG (c j) (n j) (x j) (y j)) 𝒰 (𝓝 (dist (g.fil (U.lim x)) (g.fil (U.lim y)))) := by
  have g := fun j => (hG.ex _ _ (h j)).some
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨G, _, ⟨U'⟩⟩ := RkLat.exists_ultra' 𝒰 (fun j => (g j).G) C (hC.mono fun j a => (mass_eq_of_valuedMap (g j).e).trans_le a)
  refine ⟨G, _, um U U' fun j => (g j).e, fun x y => ?_, fun x y a b => ?_⟩
  · rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
    exact (U'.tendsto_val _).congr fun j => (g j).joint _ _
  · obtain ⟨a₁, a₂⟩ := ultraproductMap_lim U U' (fun j => (g j).e) a
    obtain ⟨b₁, b₂⟩ := ultraproductMap_lim U U' (fun j => (g j).e) b
    rw [a₂, b₂]
    exact (U'.tendsto_dist a₁ b₁).congr fun j => (gradedDist_eq_dist_of_join hJ _ _ _).symm
theorem act_lim {W : Type 1} [RkLat W] (Φ Ψ : LengthPreservingMonotoneMap N W) {x z : ∀ j, Fil (T j)} (ui : Fil.UniformlySquareIntegrable 𝒰 x)
    (nr : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), dist (z j) (x j) ≤ ε)
    (le : ∀ b, Φ.f (U.cls fun j => (x j).step b) ≤ Ψ.f (U.cls fun j => (z j).step b)) :
    Φ.fil (U.lim x) = Ψ.fil (U.lim x) := by
  have uz : Fil.UniformlySquareIntegrable 𝒰 z := .of_near fun ε hε => ⟨_, ui, nr ε hε⟩
  have e : U.lim z = U.lim x := eq_of_forall_dist_le fun ε hε => le_of_tendsto (U.tendsto_dist uz ui) (nr ε hε)
  have an : ∀ y : ∀ j, Fil (T j), Antitone fun b => U.cls fun j => (y j).step b :=
    fun y _ _ h => OrderHomClass.mono U.cls fun j => (y j).anti h
  refine Fil.ext (funext fun a => ValLat.eq_of_le_of_val_le ?_ (by rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, Φ.hv, Ψ.hv]))
  rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step]
  conv_rhs => rw [← e]
  rw [U.lim_step ui, U.lim_step uz, map_biInf Φ.f.monotone Φ.hv (an _), map_biInf Ψ.f.monotone Ψ.hv (an _)]
  exact iInf₂_mono fun b _ => le b
theorem slow (hU : (𝒰 : Filter ℕ) ≤ atTop) (e : ℕ → ∀ j, LengthPreservingMonotoneMap (T j) (T j)) {x : ∀ j, Fil (T j)} (ui : Fil.UniformlySquareIntegrable 𝒰 x)
    (fx : ∀ w, (um U U (e w)).fil (U.lim x) = U.lim x) : ∃ (nb : ℕ → ℕ) (z : ∀ j, Fil (T j)), Tendsto nb 𝒰 atTop ∧
    (∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), dist (z j) (x j) ≤ ε) ∧ ∀ j, ∀ w < nb j, (e w j).fil (x j) ≤ z j := by
  have t : ∀ n, Tendsto (fun j => ∑ w ∈ Finset.range n, dist (x j) ((e w j).fil (x j))) 𝒰 (𝓝 0) := fun n => by
    have := tendsto_finset_sum (Finset.range n) (f := fun w j => dist (x j) ((e w j).fil (x j))) (a := fun _ => (0 : ℝ))
      (x := (𝒰 : Filter ℕ)) fun w _ => by
        obtain ⟨a, b⟩ := ultraproductMap_lim U U (e w) ui
        have := U.tendsto_dist ui a
        rwa [← b, fx, dist_self] at this
    simpa using this
  obtain ⟨m, hm, -, h⟩ := diag_tendsto 𝒰 hU (fun _ _ => True) (fun _ => .of_forall fun _ => trivial)
    (fun _ n j => ∑ w ∈ Finset.range n, dist (x j) ((e w j).fil (x j))) (fun _ _ => 0) fun _ => t
  choose z _ h₂ h₃ using fun j => exists_above (x j) (fun w => (e w j).fil (x j)) (Finset.range (m j))
  refine ⟨m, z, hm, fun ε hε => ((h 0).eventually_le_const hε).mono fun j a => ?_,
    fun j w l => h₂ j w (Finset.mem_range.2 l)⟩
  rw [dist_comm]
  exact (h₃ j).trans (by simpa using a)
theorem rep_dense (hU : (𝒰 : Filter ℕ) ≤ atTop) (D : ∀ j, Set (T j)) (hD : ∀ j, ValLat.cl (D j) = Set.univ) (z : N) :
    ∃ x, U.cls x = z ∧ ∀ j, x j ∈ D j := by
  obtain ⟨y, rfl⟩ := U.surj z
  choose x hx hd using fun j => ((hD j).ge (Set.mem_univ (y j))) (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, (ValLat.eq_of_d1 (tendsto_nhds_unique (U.tendsto_d1 y x) ?_)).symm, hx⟩
  exact squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun j => (hd j).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU)
end

section
variable {A : Arith} {G σ μ : Type} [Group G] [Fintype G] [Fintype σ] [Fintype μ] {π : G →* GG Name}
theorem pi_kron (t : Matrix σ σ ℚ) (c : Matrix μ μ ℚ) (x z : μ → A.M.Sub σ) (h : ∀ q q', c q q' ≠ 0 → (x q').map t ≤ z q) :
    (Sub.pi x : A.M.Sub (σ × μ)).map (t ⊗ₖ c) ≤ (Sub.pi z : A.M.Sub (σ × μ)) := by
  rintro _ ⟨v, hv, rfl⟩
  refine Sub.mem_pi.2 fun q => ?_
  have : ∀ q', c q q' • act _ t (fun s => v (s, q')) ∈ (z q).1 := fun q' => by
    by_cases e : c q q' = 0
    · rw [e, _root_.zero_smul]; exact zero_mem _
    · exact (z q).1.smul_mem _ (h q q' e ⟨_, Sub.mem_pi.1 hv q', rfl⟩)
  convert sum_mem (t := Finset.univ) fun q' _ => this q' using 1
  funext s
  rw [act_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Pi.smul_apply, act_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s' _ => by rw [kronecker_apply, mul_comm, mul_smul]
theorem inducedSub_pi_map_translationKronecker_le (k : G) (t : Matrix σ σ ℚ) (c : Matrix μ μ ℚ) (x z : μ → A.M.Sub σ)
    (h : ∀ q q', c q q' ≠ 0 → ((A.act.hom (π k⁻¹)).app σ (x q')).map t ≤ z q) :
    (ioS π (Sub.pi x : A.M.Sub (σ × μ))).map (kr ℚ k (t ⊗ₖ c)) ≤ ioS π (Sub.pi z : A.M.Sub (σ × μ)) := by
  refine (map_translationKronecker_inducedSub_le _ _ _).trans (inducedSub_mono ?_)
  rw [Hom.app_pi]
  exact pi_kron t c _ z h
theorem direct_sum_const_map_le (t : Matrix σ σ ℚ) (U : A.M.Sub Unit) :
    (HarderNarasimhan.directSumSub (fun _ => U) : A.M.Sub σ).map t ≤ (HarderNarasimhan.directSumSub (fun _ => U) : A.M.Sub σ) := by
  rintro _ ⟨v, hv, rfl⟩
  refine Wc.crossedProduct_mem_directSum_iff.2 fun s => ?_
  convert sum_mem (t := Finset.univ) fun s' _ => U.1.smul_mem (t s s') (Wc.crossedProduct_mem_directSum_iff.1 hv s') using 1
  funext u
  rw [act_apply, Finset.sum_apply]
  rfl
variable [Nonempty σ] [Nonempty μ]
def piV (A : Arith) (σ μ : Type) [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ] :
    LengthPreservingMonotoneMap (FamT (weightAux μ) μ (Tm A.toLeveledPartitionPartyModel σ)) (Tm A.toLeveledPartitionPartyModel (σ × μ)) where
  f := ⟨fun x _ => Sub.pi fun q => x q (), fun _ _ h _ => Sub.pi_mono fun q => h q ()⟩
  hv x := by
    rw [val_eq_inv_card_mul_length, FamT.val_def]
    change _ * lg (Sub.pi fun q => x q () : A.M.Sub (σ × μ)) = _
    simp only [length_pi₂, val_eq_inv_card_mul_length, weightAux, ← Finset.mul_sum, card_prod]
    push_cast; ring
  ht := funext fun _ => Sub.pi_top
def emb (A : Arith) (σ μ : Type) [Fintype σ] [Fintype μ] [Nonempty σ] [Nonempty μ] :
    LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel σ) (Tm A.toLeveledPartitionPartyModel (σ × μ)) :=
  (piV A σ μ).comp (diag (fun _ => μ) (fun _ => Tm A.toLeveledPartitionPartyModel σ) 0)
theorem emb_f (x) (u) : (emb A σ μ).f x u = Sub.pi fun _ => x () := rfl
theorem emb_inf : (emb A σ μ).Inf := fun x y => funext fun _ => Sub.pi_inf (fun _ => x ()) fun _ => y ()
theorem emb_sup (x y) : (emb A σ μ).f (x ⊔ y) = (emb A σ μ).f x ⊔ (emb A σ μ).f y :=
  funext fun _ => Sub.pi_sup (fun _ => x ()) fun _ => y ()
end

section
variable {G σ μ : Type} [Group G] [Fintype μ] [DecidableEq μ]
theorem kronecker_eq_sum_single (k : G) (t : Matrix σ σ ℤ) (c : Matrix μ μ ℂ) : kr ℂ k (intCastMatrix₂ ℂ t ⊗ₖ c) =
    ∑ q : μ × μ, c q.1 q.2 • (kr ℚ k (intCastMatrix₂ ℚ t ⊗ₖ single q.1 q.2 1)).map fun q => (q : ℂ) := by
  ext ⟨g, s, a⟩ ⟨g', s', a'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, a')]
  · by_cases h : g * k⁻¹ = g' <;> simp [kr, rightTranslationMatrix₂, intCastMatrix₂, h, mul_comm]
  · intro b _ hb
    have : ¬ (b.1 = a ∧ b.2 = a') := fun e => hb (Prod.ext e.1 e.2)
    simp [kr, single_apply, this]
  · simp
omit [Fintype μ] in
theorem translationKronecker_eq_sum_single [Fintype σ] [DecidableEq σ] (k : G) (t : Matrix σ σ ℂ) : kr ℂ k (t ⊗ₖ (1 : Matrix μ μ ℂ)) =
    ∑ q : σ × σ, t q.1 q.2 • (kr ℚ k (single q.1 q.2 1 ⊗ₖ (1 : Matrix μ μ ℚ))).map fun q => (q : ℂ) := by
  ext ⟨g, s, a⟩ ⟨g', s', a'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (s, s')]
  · by_cases h : g * k⁻¹ = g' <;> by_cases h' : a = a' <;> simp [kr, rightTranslationMatrix₂, h, h']
  · intro b _ hb
    have : ¬ (b.1 = s ∧ b.2 = s') := fun e => hb (Prod.ext e.1 e.2)
    simp [kr, single_apply, this]
  · simp
open Classical in
theorem blk_apply [DecidableEq σ] (k : μ → G) (a b : G × σ × μ) :
    blk k a b = if (a.1 * (k a.2.2)⁻¹, a.2) = b then 1 else 0 := by
  obtain ⟨g, s, a⟩ := a
  obtain ⟨g', s', a'⟩ := b
  rw [blk, Matrix.sum_apply, Finset.sum_eq_single a]
  · by_cases h : g * (k a)⁻¹ = g' <;> by_cases h' : a = a' <;> by_cases h'' : s = s' <;>
      simp_all [kr, rightTranslationMatrix₂, single_apply, one_apply]
  · intro b _ hb
    simp [kr, single_apply, hb]
  · simp
theorem blk_inv [Fintype G] [Fintype σ] [DecidableEq σ] (d : DecidableEq (G × σ × μ)) (k : μ → G) :
    (blk k⁻¹ * blk k : Matrix (G × σ × μ) _ ℂ) = (letI := d; 1) := by
  ext a b
  rw [mul_apply, Finset.sum_eq_single (a.1 * k a.2.2, a.2)]
  · simp [blk_apply, one_apply]
  · intro c _ hc
    simp [blk_apply, hc.symm]
  · simp
end

end Ov
end PeriodBoundGradedLattices
