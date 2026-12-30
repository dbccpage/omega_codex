import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.NoIntertwiners.Generic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.BoundedSections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Trace.Subquotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule Matrix
open scoped Classical
section
variable {X C n : Type} [Field C] [Fintype n] {R S : Subring (X → C)}
def matrixEntriesMemSubring (S : Subring (X → C)) (F : X → Matrix n n C) : Prop := ∀ i j, (F · i j) ∈ S
theorem matrixEntriesMemSubring.mul {F G : X → Matrix n n C} (a : matrixEntriesMemSubring S F) (b : matrixEntriesMemSubring S G) : matrixEntriesMemSubring S fun x => F x * G x := fun i j => sum_fun_mem_subring fun k => mul_mem (a i k) (b k j)
omit [Fintype n] in
theorem ite_zero_mem_functions (P : Prop) [Decidable P] {f : X → C} (m : f ∈ S) : (fun x => if P then f x else 0) ∈ S := by split_ifs; exacts [m, zero_mem _]
omit [Fintype n] in
theorem matrixEntriesMemSubring_one : matrixEntriesMemSubring S fun _ => (1 : Matrix n n C) := fun _ _ => ite_zero_mem_functions _ (one_mem S)
def onlyZeroIntertwiner {T : Type} (L M L' M' : T → Matrix n n C) : Prop := ∀ σ, (∀ t, L t * σ * M t = L' t * σ * M' t) → σ = 0
theorem onlyZeroIntertwiner_open [IsDomain R] (uf : UniqueFactorizationMonoid R) {d : R} {T : Type} {L M L' M' : T → X → Matrix n n C} (h : ∀ t, matrixEntriesMemSubring (RegularAwayFromZeros R d) (L t) ∧ matrixEntriesMemSubring (RegularAwayFromZeros R d) (M t) ∧ matrixEntriesMemSubring (RegularAwayFromZeros R d) (L' t) ∧ matrixEntriesMemSubring (RegularAwayFromZeros R d) (M' t))
    {y} (o : d.1 y ≠ 0) (u : onlyZeroIntertwiner (L · y) (M · y) (L' · y) (M' · y)) : ∃ φ : R, φ.1 y ≠ 0 ∧ ∀ x, φ.1 x ≠ 0 → d.1 x ≠ 0 ∧ onlyZeroIntertwiner (L · x) (M · x) (L' · x) (M' · x) := by
  obtain ⟨φ, a, b⟩ := (parametric_linear_system_spread_basis uf (stdBasis C n n) (Set.range fun (t : T × n × n) x σ _ => (L t.1 x * σ * M t.1 x - L' t.1 x * σ * M' t.1 x) t.2.1 t.2.2) (by
    rintro _ ⟨t, rfl⟩
    refine ⟨fun x => ⟨fun _ _ => by simp [mul_add, add_mul]; ring, fun _ _ => by simp [mul_sub]⟩, by simp; exact zero_mem _, fun i => ?_⟩
    have : matrixEntriesMemSubring (RegularAwayFromZeros R d) fun _ => stdBasis C n n i := fun a b => by rw [stdBasis_eq_single]; exact ite_zero_mem_functions _ (one_mem _)
    exact sub_mem ((((h _).1.mul this).mul (h _).2.1) _ _) ((((h _).2.2.1.mul this).mul (h _).2.2.2) _ _)) (u := fun x => onlyZeroIntertwiner (L · x) (M · x) (L' · x) (M' · x))
    (fun x _ => ⟨Iff.rfl, by simp only [onlyZeroIntertwiner, Set.forall_mem_range, Prod.forall, Matrix.sub_apply, sub_eq_zero, Matrix.ext_iff]⟩) o).2.1 u
  exact ⟨d * φ, mul_ne_zero o a, fun x q => ⟨left_ne_zero_of_mul q, b x (right_ne_zero_of_mul q)⟩⟩
theorem exists_linearMap_factor_of_ker_le {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] (r : V →ₗ[K] W) (τ : V →ₗ[K] Z) (k : ∀ v, r v = 0 → τ v = 0) :
    ∃ σ : W →ₗ[K] Z, ∀ v, σ (r v) = τ v := by
  obtain ⟨g, e⟩ := LinearMap.exists_extend ((LinearMap.ker r).liftQ τ k ∘ₗ r.quotKerEquivRange.symm.toLinearMap)
  exact ⟨g, fun v => (LinearMap.congr_fun e ⟨_, v, rfl⟩).trans (congrArg ((LinearMap.ker r).liftQ τ k) (r.quotKerEquivRange_symm_apply_image v _))⟩
def npQ (b : n → C) (j : n) : Matrix n n C := of fun a c => (if a = c then b j else 0) - if c = j then b a else 0
theorem mulVec_eq_smul_sub_smul (b : n → C) (j u) : npQ b j *ᵥ u = b j • u - u j • b := funext fun a => by simp [npQ, mulVec, dotProduct, sub_mul, mul_comm (b a)]
end
variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] {N : Set (U → U)} {ψ χ : Pt p U} {Y : Submodule ℂ_[p] (U → ℂ_[p])}
theorem hasNoInvariantMap_of_unlinked_steps [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles χ)] (sB : IsStableCocycleSubmodule N χ (TwistedCoboundaries χ)) (sY : IsStableCocycleSubmodule N ψ Y) (dj : ∀ S T' T, IsSimpleStep₃ N ψ S Y → IsSimpleStep₃ N χ T' T → an N S Y = an N T' T → Y ≤ S) : HasNoInvariantMap N ψ χ Y := by
  intro Γ tot h w₀ m₀
  by_contra n₀
  let im : Submodule ℂ_[p] (U → ℂ_[p]) → Submodule ℂ_[p] (U → ℂ_[p]) := fun X => (Γ ⊓ X.comap (LinearMap.fst _ _ _)).map (LinearMap.snd _ _ _)
  have st : ∀ X T, IsStableCocycleSubmodule N ψ X → IsStableCocycleSubmodule N χ T → IsStableCocycleSubmodule N χ (T ⊔ im X) := fun X T a b => ⟨b.1.trans le_sup_left, sup_le b.2.1 (by rintro _ ⟨w, o, rfl⟩; exact (h w o.1).2.1), fun k i =>
    (sup_le (fun c o => mem_sup_left (b.2.2 k i c o)) (by rintro _ ⟨w, o, rfl⟩; exact mem_sup_right ⟨_, ⟨(h w o.1).2.2.2 k i, a.2.2 k i _ o.2⟩, rfl⟩) : _ ≤ (T ⊔ im X).comap (LinearMap.funLeft _ _ k))⟩
  have sT := st Y _ sY sB
  have mT : ∀ w ∈ Γ, w.2 ∈ TwistedCoboundaries χ ⊔ im Y := fun w o => mem_sup_right ⟨w, ⟨o, (h w o).1⟩, rfl⟩
  obtain ⟨T', ⟨s', lt⟩, mx⟩ : ∃ T', Maximal (fun X => IsStableCocycleSubmodule N χ X ∧ X < TwistedCoboundaries χ ⊔ im Y) T' := by
    obtain ⟨T', a, b⟩ := Set.Finite.exists_maximalFor' (fun X : Submodule ℂ_[p] (U → ℂ_[p]) => finrank ℂ_[p] X) {X | IsStableCocycleSubmodule N χ X ∧ X < TwistedCoboundaries χ ⊔ im Y}
      ((Set.finite_Iic (finrank ℂ_[p] (ContinuousTwistedCocycles χ))).subset (by rintro _ ⟨X, o, rfl⟩; exact finrank_mono o.1.2.1)) ⟨_, sB, left_lt_sup.2 fun o => n₀ (sup_le le_rfl o (mT _ m₀))⟩
    refine ⟨T', a, fun X o l => ?_⟩
    have := finiteDimensional_of_le o.1.2.1
    exact (eq_of_le_of_finrank_le l (b o (finrank_mono l))).ge
  have cT : IsSimpleStep₃ N χ T' (TwistedCoboundaries χ ⊔ im Y) := ⟨s', sT, lt, fun X a b c => by_contra fun o => b.not_ge (mx ⟨a, c.lt_of_ne o⟩ b.le)⟩
  let S := (Γ ⊓ T'.comap (LinearMap.snd _ _ _)).map (LinearMap.fst _ _ _)
  have key : ∀ w ∈ Γ, w.1 ∈ S ↔ w.2 ∈ T' := fun w o => ⟨fun ⟨w', a, b⟩ => by
    simpa using add_mem (s'.1 ((h _ (sub_mem o a.1)).2.2.1 (by rw [Prod.fst_sub, show w'.1 = w.1 from b, sub_self]; exact zero_mem _))) a.2, fun a => ⟨w, ⟨o, a⟩, rfl⟩⟩
  have lS : S ≤ Y := by rintro _ ⟨w, o, rfl⟩; exact (h w o.1).1
  have ne : ¬ Y ≤ S := fun o => lt.not_ge (sup_le s'.1 (by rintro _ ⟨w, a, rfl⟩; exact (key w a.1).1 (o a.2)))
  have bs : ∀ b : (U → U) →₀ ℂ_[p], ↑b.support ⊆ N → ∀ w ∈ Γ, (b.sum fun k a => a • w.1 ∘ k) ∈ S ↔ (b.sum fun k a => a • w.2 ∘ k) ∈ T' := fun b s w o => by
    have := key _ (finsupp_sum_smul_mem_of_support_subset s (h w o).2.2.2)
    simpa only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] using this
  refine ne (dj S T' _ ⟨⟨fun c o => ?_, lS.trans sY.2.1, ?_⟩, sY, lt_of_le_not_ge lS ne, fun X a b c => c.antisymm fun v o => ?_⟩ cT (Set.ext fun b => and_congr_right fun s => ⟨fun o z i => ?_, fun o c i => ?_⟩))
  · obtain ⟨z, i⟩ := tot c (sY.1 o)
    exact (key _ i).2 (s'.1 ((h _ i).2.2.1 o))
  · rintro k i _ ⟨w, o, rfl⟩
    exact ⟨_, ⟨(h w o.1).2.2.2 k i, s'.2.2 k i _ o.2⟩, rfl⟩
  · obtain ⟨z, i⟩ := tot v o
    obtain ⟨t, j, _, ⟨w, l, rfl⟩, e⟩ := mem_sup.1 ((cT.2.2.2 _ (st X _ a s') (left_lt_sup.2 fun q => b.not_ge fun u r => (tot u (c r)).elim fun z i => (key _ i).2 (q ⟨_, ⟨i, r⟩, rfl⟩))
      (sup_le lt.le (by rintro _ ⟨w, o, rfl⟩; exact mT w o.1))).ge (mT _ i))
    simpa using add_mem (b.le ((key _ (sub_mem i l.1)).2 (Set.mem_of_eq_of_mem (sub_eq_of_eq_add e.symm) j))) l.2
  · obtain ⟨u, j, _, ⟨w, l, rfl⟩, rfl⟩ := mem_sup.1 i
    convert add_mem (finsupp_sum_smul_mem_of_support_subset s fun k q => s'.2.2 k q u (s'.1 j)) ((bs b s w l.1).1 (o _ l.2)) using 1
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun k _ => smul_add _ _ _
  · obtain ⟨z, j⟩ := tot c i
    exact (bs b s _ j).2 (o _ (mT _ j))
variable {K n A : Type} [Group K] [Fintype n] [CommRing A] {r : K →* MulAut U} {x : n → U} {J : K → Matrix n n A} {e e' : A →+* ℂ_[p]}
theorem hasNoInvariantMap_linear_system (h : ulH r x J e ψ) (h' : ulH r x J e' χ) (s : IsStableCocycleSubmodule (Set.range fun k => ⇑(r k)) ψ Y) {P : Matrix n n ℂ_[p]} (hP : ProjectsOntoValues x Y P.mulVecLin) {j} (nj : χ (x j) - 1 ≠ 0) {μ : n → ℂ_[p]}
    (z : ∀ w, μ ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w) : HasNoInvariantMap (Set.range fun k => ⇑(r k)) ψ χ Y ↔ onlyZeroIntertwiner (Sum.elim ![1, of fun _ => Pi.single j 1, of fun _ => μ, 1] fun _ => npQ (χ ∘ x - 1) j)
      (Sum.elim ![P, 1, 1, of fun i _ => ψ (x i) - 1] fun k => (J k).map e * P) (Sum.elim ![1, 0, 0, 0] fun k => npQ (χ ∘ x - 1) j * (J k).map e') fun _ => 1 := by
  have bz := twistedCoboundaries_le_cocycles h'.1
  have bx : ∀ t : ℂ_[p], (t • (⇑χ - 1)) ∘ x = t • (χ ∘ x - 1) := fun _ => rfl
  have kB : ∀ c ∈ ContinuousTwistedCocycles χ, npQ (χ ∘ x - 1) j *ᵥ (c ∘ x) = 0 ↔ c ∈ TwistedCoboundaries χ := fun c m => by
    rw [mulVec_eq_smul_sub_smul]
    refine ⟨fun o => ?_, fun o => ?_⟩
    · have := (h'.2.2 _ (sub_mem (smul_mem _ (χ (x j) - 1) m) (bz (smul_mem _ (c (x j)) (sub_one_mem_coboundaries χ))))).1 o
      exact (smul_mem_iff _ nj).1 (sub_eq_zero.1 this ▸ smul_mem _ _ (sub_one_mem_coboundaries χ))
    · obtain ⟨t, rfl⟩ := mem_span_singleton.1 o
      funext a; simp; ring
  have pP : ∀ c ∈ Y, P *ᵥ (c ∘ x) = c ∘ x := hP.2
  have eq : ∀ σ : Matrix n n ℂ_[p], (∀ t : Fin 4 ⊕ K, Sum.elim ![1, of fun _ => Pi.single j 1, of fun _ => μ, 1] (fun _ => npQ (χ ∘ x - 1) j) t * σ * Sum.elim ![P, 1, 1, of fun i _ => ψ (x i) - 1] (fun k => (J k).map e * P) t =
      Sum.elim ![1, 0, 0, 0] (fun k => npQ (χ ∘ x - 1) j * (J k).map e') t * σ * 1) ↔ ((∀ w, σ *ᵥ P *ᵥ w = σ *ᵥ w) ∧ (∀ w, (σ *ᵥ w) j = 0) ∧ (∀ w, μ ⬝ᵥ σ *ᵥ w = 0) ∧ σ *ᵥ (ψ ∘ x - 1) = 0) ∧
      ∀ k w, npQ (χ ∘ x - 1) j *ᵥ σ *ᵥ (J k).map e *ᵥ P *ᵥ w = npQ (χ ∘ x - 1) j *ᵥ (J k).map e' *ᵥ σ *ᵥ w := fun σ => by
    simp only [Sum.forall, Fin.forall_fin_succ, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_succ, one_mul, mul_one, zero_mul, IsEmpty.forall_iff, and_true]
    refine and_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) (forall_congr' fun k => ?_)
    · simp only [ext_iff_mulVec, mulVec_mulVec]
    · simp only [ext_iff_mulVec, ← mulVec_mulVec, zero_mulVec]
      exact forall_congr' fun w => ⟨fun o => (single_one_dotProduct ..).symm.trans (congrFun o j), fun o => funext fun _ => (single_one_dotProduct ..).trans o⟩
    · simp only [ext_iff_mulVec, ← mulVec_mulVec, zero_mulVec]
      exact forall_congr' fun w => ⟨fun o => congrFun o j, fun o => funext fun _ => o⟩
    · exact ⟨fun o => funext fun a => congrFun (congrFun o a) j, fun o => Matrix.ext fun a _ => congrFun o a⟩
    · simp only [ext_iff_mulVec, ← mulVec_mulVec]
  simp only [onlyZeroIntertwiner, eq]
  refine ⟨fun H σ ⟨⟨e1, e2, e3, e4⟩, e5⟩ => ext_iff_mulVec.2 fun w => ?_, fun H Γ tot g w m => ?_⟩
  · let Γ := Y.prod (ContinuousTwistedCocycles χ) ⊓ LinearMap.eqLocus ((npQ (χ ∘ x - 1) j).mulVecLin ∘ₗ LinearMap.funLeft _ _ x ∘ₗ .snd _ _ _) ((npQ (χ ∘ x - 1) j).mulVecLin ∘ₗ σ.mulVecLin ∘ₗ LinearMap.funLeft _ _ x ∘ₗ .fst _ _ _)
    have mΓ : ∀ w, w ∈ Γ ↔ (w.1 ∈ Y ∧ w.2 ∈ ContinuousTwistedCocycles χ) ∧ npQ (χ ∘ x - 1) j *ᵥ (w.2 ∘ x) = npQ (χ ∘ x - 1) j *ᵥ σ *ᵥ (w.1 ∘ x) := fun _ => Iff.rfl
    obtain ⟨c, m, o⟩ := hP.1 w
    obtain ⟨d, m', o'⟩ := (z _).1 (e3 (c ∘ x))
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 (H Γ (fun c m => ((z _).1 (e3 (c ∘ x))).imp fun d o => (mΓ _).2 ⟨⟨m, o.1⟩, congrArg _ o.2⟩) (fun w m => by
      obtain ⟨⟨a, b⟩, q⟩ := (mΓ w).1 m
      refine ⟨a, b, fun o => (kB _ b).1 ?_, ?_⟩
      · obtain ⟨t, o⟩ := mem_span_singleton.1 o
        rw [q, ← o, show (t • fun u => ψ u - 1) ∘ x = t • (ψ ∘ x - 1) from rfl, mulVec_smul, e4, smul_zero, mulVec_zero]
      rintro _ ⟨k, rfl⟩
      obtain ⟨d, m', o'⟩ := (z _).1 (e3 (w.1 ∘ x))
      refine (mΓ _).2 ⟨⟨s.2.2 _ ⟨k, rfl⟩ _ a, ((h'.2.2 _ b).2 k).1⟩, ?_⟩
      have i := (kB _ (sub_mem b m')).1 (by rw [Pi.sub_comp, mulVec_sub, o', q, sub_self])
      have := (kB _ (sub_mem b m')).2 i
      rw [← comp_eq_self_of_mem_bc (h'.2.1 k) i, Pi.sub_comp, Pi.sub_comp, mulVec_sub, sub_eq_zero] at this
      change _ *ᵥ (w.2 ∘ r k) ∘ x = _ *ᵥ _ *ᵥ (w.1 ∘ r k) ∘ x
      rw [this, ← ((h.2.2 _ (s.2.1 a)).2 k).2, ← pP _ a, e5, ← o', ((h'.2.2 _ m').2 k).2]) (c, d) ((mΓ _).2 ⟨⟨m, m'⟩, congrArg _ o'⟩))
    have t0 := (mul_eq_zero.1 ((congrFun o' j).trans (e2 _))).resolve_right nj
    rw [← e1, show P *ᵥ w = c ∘ x from o, ← o', t0, zero_smul, zero_mulVec]; rfl
  obtain ⟨τ, hτ⟩ := exists_linearMap_factor_of_ker_le (LinearMap.funLeft _ _ x ∘ₗ .fst _ _ _ ∘ₗ Γ.subtype) ((npQ (χ ∘ x - 1) j).mulVecLin ∘ₗ LinearMap.funLeft _ _ x ∘ₗ .snd _ _ _ ∘ₗ Γ.subtype) fun v o =>
    (kB _ (g _ v.2).2.1).2 ((g _ v.2).2.2.1 (((h.2.2 _ (s.2.1 (g _ v.2).1)).1 o).symm ▸ zero_mem _))
  have k1 : ∀ c d, (c, d) ∈ Γ → (LinearMap.toMatrix' τ * P) *ᵥ (c ∘ x) = npQ (χ ∘ x - 1) j *ᵥ (d ∘ x) := fun c d m => by
    rw [← mulVec_mulVec, pP c (g _ m).1, LinearMap.toMatrix'_mulVec]; exact hτ ⟨_, m⟩
  have pp : ∀ w, P *ᵥ P *ᵥ w = P *ᵥ w := fun w => by obtain ⟨c, m, o⟩ := hP.1 w; rw [show P *ᵥ w = c ∘ x from o, pP c m]
  have e1 : ∀ w, (LinearMap.toMatrix' τ * P) *ᵥ P *ᵥ w = (LinearMap.toMatrix' τ * P) *ᵥ w := fun w => by rw [← mulVec_mulVec, pp, mulVec_mulVec]
  generalize LinearMap.toMatrix' τ * P = σ at k1 e1
  have k2 : ∀ w, ∃ c d, (c, d) ∈ Γ ∧ P *ᵥ w = c ∘ x ∧ σ *ᵥ w = ((χ (x j) - 1) • d - d (x j) • (⇑χ - 1)) ∘ x := fun w => by
    obtain ⟨c, m, o⟩ := hP.1 w
    obtain ⟨d, m⟩ := tot c m
    exact ⟨c, d, m, o, by rw [← e1, show P *ᵥ w = c ∘ x from o, k1 c d m, mulVec_eq_smul_sub_smul]; rfl⟩
  have mz : ∀ c d, (c, d) ∈ Γ → (χ (x j) - 1) • d - d (x j) • (⇑χ - 1) ∈ ContinuousTwistedCocycles χ := fun c d m => sub_mem (smul_mem _ _ (g _ m).2.1) (bz (smul_mem _ _ (sub_one_mem_coboundaries χ)))
  refine (kB _ (g _ m).2.1).1 ((k1 _ _ m).symm.trans ((congrArg (· *ᵥ _) (H σ ⟨⟨e1, fun w => ?_, fun w => ?_, ?_⟩, fun k w => ?_⟩)).trans (zero_mulVec _)))
  · obtain ⟨c, d, -, -, o⟩ := k2 w
    simp [o, mul_comm]
  · obtain ⟨c, d, m, -, o⟩ := k2 w
    exact (z _).2 ⟨_, mz c d m, o.symm⟩
  · obtain ⟨d, m⟩ := tot _ (s.1 (sub_one_mem_coboundaries ψ))
    exact (k1 _ d m).trans ((kB _ (g _ m).2.1).2 ((g _ m).2.2.1 (sub_one_mem_coboundaries ψ)))
  obtain ⟨c, d, m, a, o⟩ := k2 w
  rw [a, o, ((h.2.2 _ (s.2.1 (g _ m).1)).2 k).2, ((h'.2.2 _ (mz c d m)).2 k).2, k1 _ _ ((g _ m).2.2.2 _ ⟨k, rfl⟩), mulVec_eq_smul_sub_smul, mulVec_eq_smul_sub_smul, mulVec_eq_smul_sub_smul]
  funext a
  simp [h'.2.1] <;> ring
end ProPGrothendieck.VirtuallySolubleAction
