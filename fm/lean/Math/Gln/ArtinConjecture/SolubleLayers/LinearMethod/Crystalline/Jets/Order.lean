import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.ScalarExtension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.PolarisedDeterminants
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open IsLocalRing TensorProduct Module
variable {O W T U Q E J C A : Type} [CommRing O] [CommRing W] [CommRing T] [CommRing U] [CommRing Q] [Field E] [CommRing J] [Algebra E J]

theorem isLocal_of_nil [IsLocalRing W] [Algebra W Q] (r : Q →ₐ[W] W) (nil : ∀ x, r x = 0 → IsNilpotent x) : IsLocalRing Q :=
  have : IsLocalHom r.toRingHom := ⟨fun x u => by
    simpa using (nil (x - algebraMap _ _ (r x)) (by simp)).isUnit_add_right_of_commute (u.map (algebraMap W Q)) (.all _ _)⟩
  r.toRingHom.domain_isLocalRing

variable (W) in
theorem exists_aug [Algebra O W] [Algebra O T] (a : T →ₐ[O] O) (nil : ∀ x, a x = 0 → IsNilpotent x) :
    ∃ r : W ⊗[O] T →ₐ[W] W, (∀ x, r (1 ⊗ₜ x) = algebraMap _ _ (a x)) ∧ ∀ x, r x = 0 → IsNilpotent x := by
  let r := Algebra.TensorProduct.lift (.id W W) ((Algebra.ofId O W).comp a) fun _ _ => .all _ _
  have (x : W ⊗[O] T) : IsNilpotent (x - algebraMap W _ (r x)) := by
    induction x with
    | zero => simp
    | add x y h k => rw [map_add, map_add, add_sub_add_comm]; exact (Commute.all _ _).isNilpotent_add h k
    | tmul w x =>
      have := ((nil (x - a x • 1) (by simp)).map (Algebra.TensorProduct.includeRight (R := O) (A := W))).smul w
      simpa [r, smul_sub, tmul_sub, smul_tmul', Algebra.algebraMap_eq_smul_one (R := O)] using this
  exact ⟨r, by simp [r], fun x h => by simpa only [h, map_zero, sub_zero] using this x⟩

variable (C Q) in
theorem exists_norm [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [Algebra C Q] [Module.Finite C Q] [Nontrivial Q] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra C A), NormOneClass A ∧ IsUltrametricDist A ∧ Nonempty (Q ≃ₐ[C] A) := by
  obtain ⟨V, _, _, _, ⟨e⟩⟩ : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace C V), IsUltrametricDist V ∧ Nonempty (Q ≃ₗ[C] V) :=
    ⟨Fin _ → C, _, inferInstance, inferInstance, ⟨(finBasis C Q).equivFun⟩⟩
  have := e.finiteDimensional
  have := e.injective.nontrivial
  obtain ⟨f, hf⟩ : ∃ f : Q →ₐ[C] V →L[C] V, Function.Injective f :=
    let g := (e.conjAlgEquiv C).trans (End.toContinuousLinearMap V)
    ⟨g.toAlgHom.comp (Algebra.lmul C Q), g.injective.comp Algebra.lmul_injective⟩
  let n := NormedCommRing.induced Q _ f hf
  refine ⟨Q, n, .induced C Q _ f, .induced Q _ f, IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_, ⟨.refl⟩⟩
  change ‖f _‖ ≤ max ‖f x‖ ‖f y‖
  rw [map_add]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((f x).le_of_opNorm_le le_sup_left v) ((f y).le_of_opNorm_le le_sup_right v))

theorem exists_lift [IsLocalRing T] [IsLocalRing U] {o : O →+* T} {i : O →+* W} {t : T →+* U} {w : W →+* U} (h : CA.IsScalars o i t w)
    (I : Ideal Q) [IsAdicComplete I Q] (f : T →+* Q) (g : W →+* Q) (e : ∀ s, f (o s) = g (i s)) (le : (maximalIdeal T).map f ≤ I) :
    ∃ r : U →+* Q, (∀ x, r (t x) = f x) ∧ ∀ x, r (w x) = g x := by
  have z (n : ℕ) : (maximalIdeal T).map ((Ideal.Quotient.mk (I ^ n)).comp f) ^ n = ⊥ := by
    rw [← Ideal.map_map, ← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_right_mono le n)
  choose r a b using fun n => h.lift _ _ ((Ideal.Quotient.mk _).comp g) n (by simp [e]) (z n)
  have c : ∀ {m n} (l : m ≤ n), (Ideal.Quotient.factorPow I l).comp (r n) = r m := fun {m n} l => RingHom.ext fun u => by
    obtain ⟨v, hv, d⟩ := h.dense u m
    have k (r : U →+* Q ⧸ I ^ m) (e : r.comp t = (Ideal.Quotient.mk _).comp f) : r u = r v := by
      have := Ideal.mem_map_of_mem r d
      rwa [Ideal.map_pow, Ideal.map_map, e, z, Ideal.mem_bot, map_sub, sub_eq_zero] at this
    rw [k _ (by ext; simp [a]), k (r m) (RingHom.ext (a m))]
    refine (sup_le ?_ ?_ : _ ≤ ((Ideal.Quotient.factorPow I l).comp (r n)).eqLocus (r m)) hv <;> rintro _ ⟨x, rfl⟩ <;> simp [a, b]
  exact ⟨IsAdicComplete.liftRingHom I r c, congrFun (IsHausdorff.funext' I (by simp [a])), congrFun (IsHausdorff.funext' I (by simp [b]))⟩

theorem isPoint_of_nil [IsLocalRing W] [IsLocalRing Q] [IsNoetherianRing Q] [Algebra W Q] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
    {v : W →+* C} (hv : IsPoint v) (r : Q →ₐ[W] W) (nil : ∀ x, r x = 0 → IsNilpotent x) {d : ℕ} (e : Basis (Fin d) W Q) (ι : Q →+* A)
    (h : ∀ x, ι (algebraMap _ _ x) = algebraMap _ _ (v x)) : IsPoint ι := by
  obtain ⟨M, ρ, ρ0, ρ1, b⟩ := hv
  obtain ⟨s, ρs, s1⟩ := exists_between ρ1
  have s0 := ρ0.trans_lt ρs
  have M0 : 0 ≤ M := by simpa using b 0 0
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical Q
  have := IsLocalHom.of_surjective r.toRingHom fun x => ⟨_, r.commutes x⟩
  have le : maximalIdeal Q ≤ nilradical Q ⊔ (maximalIdeal W).map (algebraMap _ _) := fun x m => by
    rw [← sub_add_cancel x (algebraMap _ _ (r x))]
    exact Submodule.add_mem_sup (nil _ (by simp)) (Ideal.mem_map_of_mem _ (map_nonunit r.toRingHom x m))
  refine ⟨∑ i, M / s ^ N * ‖ι (e i)‖, s, s0.le, s1, fun k x m => ?_⟩
  have m : x ∈ maximalIdeal W ^ (k - N) • (⊤ : Submodule W Q) := by
    obtain l | l := le_total k N
    · simp [l, Ideal.map_top]
    obtain ⟨k, rfl⟩ := exists_add_of_le l
    simpa [hN, Ideal.map_pow] using Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono le _ m)
  rw [← e.sum_repr x, map_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def, norm_smul, mul_right_comm]
  gcongr
  grw [b (k - N) _ (by simpa using Submodule.smul_top_le_comap_smul_top _ (e.coord i) m), ρs]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0.le s1.le (by omega)) M0

variable [IsDomain O] [IsDiscreteValuationRing O] [Algebra O E] [IsFractionRing O E] [Algebra O J] [IsScalarTower O E J] [Module.Finite E J]
  [IsLocalRing T] [IsNoetherianRing T] [Algebra O T] [Algebra T J] [IsScalarTower O T J]
  (o : T →ₐ[O] O) (a : J →ₐ[E] E) (nil : ∀ x, a x = 0 → IsNilpotent x) (res : ∀ t, a (algebraMap T J t) = algebraMap O E (o t))
  {p : ℕ} [Fact p.Prime] {K : Subgroup (𝔾 p)} {S : Set (Place p)} {n : Type} [Fintype n] [DecidableEq n] {r : MatRep K n J}
  (rep : r.IsRep T S) (int : ∀ g i j, ∃ x : O, algebraMap O E x = a (r g i j))
include nil res rep int

theorem exists_order₀ : ∃ (L : Type) (_ : CommRing L) (_ : Algebra O L) (_ : Algebra T L) (_ : IsScalarTower O T L) (j : L →ₐ[T] J) (b : L →ₐ[O] O)
    (ρ : MatRep K n L), ρ.IsRep T S ∧ (∀ g i k, j (ρ g i k) = r g i k) ∧ (∀ x, b x = 0 → IsNilpotent x) ∧
    ∃ (d : ℕ) (e : Basis (Fin d) O L) (f : Basis (Fin d) E J), ∀ k, j (e k) = f k := by
  obtain ⟨s₀, hs₀⟩ := IsNoetherian.noetherian (LinearMap.ker a.toLinearMap)
  let N := (⨆ (i) (k), Submodule.span T (.range (r · i k))) ⊔ .span T (insert 1 s₀)
  have fg : N.FG := (Submodule.fg_iSup _ fun i => Submodule.fg_iSup _ fun k => (rep.cont i k).fg_span).sup (Submodule.fg_span (Set.toFinite _))
  obtain ⟨s, hs⟩ := fg.of_le (inf_le_left (b := (RingHom.ker a).restrictScalars T))
  have s0 (x) (h : x ∈ s) : a x = 0 := (hs.le (Submodule.subset_span h)).2
  obtain ⟨L, fin, mem, val⟩ : ∃ L : Subalgebra T J, Module.Finite T L ∧ (∀ x ∈ N, a x = 0 → x ∈ L) ∧ ∀ x ∈ L, a x ∈ (⊥ : Subalgebra O E) :=
    ⟨Algebra.adjoin T s, Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x h => (nil x (s0 x h)).elim fun m e => ⟨.X ^ m, by simp, by simpa⟩,
      fun x h k => Algebra.span_le_adjoin T _ (hs.ge ⟨h, k⟩), fun x h => by
        induction h using Algebra.adjoin_induction with
        | mem x h => simp [s0 x h]
        | algebraMap t => simp [res]
        | add _ _ _ _ h k => simpa using add_mem h k
        | mul _ _ _ _ h k => simpa using mul_mem h k⟩
  have ent (g i k) : r g i k ∈ L := by
    obtain ⟨x, e⟩ := int g i k
    rw [← sub_add_cancel (r g i k) (algebraMap O T x • 1)]
    exact add_mem (mem _ (Submodule.sub_mem_sup (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨g, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))) (by rw [map_sub, Algebra.smul_def]; simp [res, e])) (L.smul_mem L.one_mem _)
  have inj := Matrix.map_injective (m := n) (n := n) (f := L.val) Subtype.val_injective
  let ρ : MatRep K n L := ⟨⟨fun g => .of fun i k => ⟨_, ent g i k⟩, inj ((map_one r).trans (map_one L.val.mapMatrix).symm)⟩,
    fun g h => inj (Eq.trans (by exact map_mul r g h) (map_mul L.val.mapMatrix _ _).symm)⟩
  let j := L.val.restrictScalars O
  have : Module.Finite O L := by
    let _ : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    obtain ⟨P, fP, hP, -⟩ := D.isCont_jet o (IsScalarTower.toAlgHom O T J) (fun t h => nil _ (by simp [res, h]))
      (fun t (h : algebraMap T J t = 0) => by simpa [h] using (res t).symm) (h := id) ⟨⊤, Module.Finite.fg_top, by simp, by simp⟩
    obtain ⟨m, y, hy⟩ := fin.exists_fin
    refine ⟨Submodule.fg_of_fg_map_injective j.toLinearMap Subtype.val_injective ((fP.mul (Submodule.fg_span (Set.finite_range (j ∘ y)))).of_le ?_)⟩
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun T).1 hy.ge x
    simp only [map_sum, Algebra.smul_def]
    exact sum_mem fun i _ => Submodule.mul_mem_mul (hP (c i)) (Submodule.subset_span ⟨i, rfl⟩)
  have : IsTorsionFree O J := .trans_faithfulSMul O E J
  have : IsTorsionFree O L := Function.Injective.moduleIsTorsionFree j Subtype.val_injective (map_smul j)
  have e := finBasis O L
  let b := ((a.restrictScalars O).comp j).codRestrict ⊥ fun x => val x x.2
  have u := Algebra.botEquivOfInjective (IsFractionRing.injective O E)
  refine ⟨L, _, inferInstance, _, inferInstance, L.val, u.toAlgHom.comp b, ρ,
    ⟨rep.p_mem, fun i k => .of_injective L.val.toLinearMap Subtype.val_injective (rep.cont i k),
      fun g h => inj ((rep.unr g h).trans (map_one L.val.mapMatrix).symm)⟩, fun _ _ _ => rfl,
    fun x h => (IsNilpotent.map_iff (f := j) Subtype.val_injective).1 (nil _ (congrArg Subtype.val ((map_eq_zero_iff u u.injective (x := b x)).1 h))),
    _, e, .mk ((LinearIndependent.iff_fractionRing O E).1 (e.linearIndependent.map_injOn j.toLinearMap Subtype.val_injective.injOn)) fun x _ => ?_, by simp [j]⟩
  have sp (x) (h : x ∈ L) : x ∈ Submodule.span E (.range (j.toLinearMap ∘ e)) := Submodule.span_subset_span O E _ (by
    rw [Set.range_comp]; exact Submodule.apply_mem_span_image_of_mem_span j.toLinearMap (e.mem_span ⟨x, h⟩))
  rw [← sub_add_cancel x (a x • 1)]
  exact add_mem (Submodule.span_le.2 (fun y h => sp y (mem y (Submodule.mem_sup_right (Submodule.subset_span (.inr h))) (hs₀.le (Submodule.subset_span h))))
    (hs₀.ge (by simp))) (Submodule.smul_mem _ _ (sp _ L.one_mem))

theorem exists_order [CA.IsCNL W] [IsLocalRing U] [NormedField C] [NormedCommRing A] [NormedAlgebra C A] {i : O →+* W} {t : T →+* U} {w : W →+* U}
    (hi : IsLocalHom i) (sc : CA.IsScalars (algebraMap O T) i t w) {v : W →+* C} (hv : IsPoint v) (q : J →+* A)
    (hq : ∀ x, q (algebraMap O J x) = algebraMap C A (v (i x))) (bs : ∀ d (f : Basis (Fin d) E J), ∃ g : Basis (Fin d) C A, ∀ k, q (f k) = g k) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (_ : PComplete p Λ) (_ : Algebra W Λ) (ι : Λ →+* A) (z : U →+* Λ) (ρ : MatRep K n Λ),
      IsPoint ι ∧ (∀ x, ι (algebraMap W Λ x) = algebraMap C A (v x)) ∧ (∃ (d : ℕ) (e : Basis (Fin d) W Λ) (f : Basis (Fin d) C A), ∀ k, ι (e k) = f k) ∧
      IsLocalHom z ∧ (∀ x, ι (z (t x)) = q (algebraMap T J x)) ∧ (∀ x, z (w x) = algebraMap W Λ x) ∧ ρ.IsRep Λ S ∧ ∀ g i k, ι (ρ g i k) = q (r g i k) := by
  obtain ⟨L, _, _, _, _, j, b, ρ, hρ, jρ, nb, d, e, f, ef⟩ := exists_order₀ o a nil res rep int
  obtain ⟨Λ, _, _, l, s, ι, e', lO, sl, ns, ιW, ιl, le⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : Algebra W Λ) (l : L →+* Λ) (s : Λ →ₐ[W] W) (ι : Λ →+* A)
      (e' : Basis (Fin d) W Λ), (∀ x, l (algebraMap O L x) = algebraMap W Λ (i x)) ∧ (∀ x, s (l x) = i (b x)) ∧ (∀ x, s x = 0 → IsNilpotent x) ∧
      (∀ x, ι (algebraMap W Λ x) = algebraMap C A (v x)) ∧ (∀ x, ι (l x) = q (j x)) ∧ ∀ k, e' k = l (e k) := by
    let _ := i.toAlgebra
    obtain ⟨s, h₁, h₂⟩ := exists_aug W b nb
    obtain ⟨ι, k₁, k₂⟩ := CA.exists_tensor_lift (O := O) ((algebraMap C A).comp v) (q.comp j.toRingHom) fun x =>
      ((congrArg q ((j.restrictScalars O).commutes x)).trans (hq x)).symm
    exact ⟨W ⊗[O] L, _, _, Algebra.TensorProduct.includeRight.toRingHom, s, ι, e.baseChange W, AlgHom.commutes _, h₁, h₂, k₁, k₂, by simp⟩
  have := isLocal_of_nil s ns
  have := CA.isCNL_of_finite_of_isLocalRing (algebraMap W Λ) (RingHom.finite_algebraMap.2 (.of_basis e'))
  let _ := (l.comp (algebraMap T L)).toAlgebra
  have loc : IsLocalHom (algebraMap T Λ) := ⟨fun x u =>
    let c := b.comp (IsScalarTower.toAlgHom O T L)
    (IsLocalHom.of_surjective c.toRingHom fun x => ⟨_, c.commutes x⟩).1 x (hi.1 (b _) (by rw [← sl]; exact u.map s))⟩
  obtain ⟨z, zt, zw⟩ := exists_lift sc (maximalIdeal Λ) (algebraMap T Λ) (algebraMap W Λ)
    (fun x => by rw [← lO, IsScalarTower.algebraMap_apply O T L]; rfl) (map_maximalIdeal_le _)
  have pm : (p : Λ) ∈ maximalIdeal Λ := by simpa only [map_natCast] using map_nonunit (algebraMap T Λ) _ rep.p_mem
  obtain ⟨g, fg⟩ := bs d f
  refine ⟨Λ, _, this, .of_mem _ pm, _, ι, z, ρ.map l, isPoint_of_nil hv s ns e' ι ιW, ιW, ⟨d, e', g, by simp [*]⟩, ⟨fun x u => by_contra fun m => ?_⟩,
    fun x => by rw [zt, ← j.commutes]; exact ιl _, zw, ⟨pm, (hρ.cont.map (⟨l, fun _ => rfl⟩ : L →ₐ[T] Λ)).extend Λ,
      fun g h => (congrArg l.mapMatrix (hρ.unr g h)).trans (map_one _)⟩, fun g i k => (ιl _).trans (congrArg q (jρ g i k))⟩
  obtain ⟨N, hN⟩ := sc.ge
  exact (Ideal.map_le_iff_le_comap (K := (maximalIdeal Λ).comap z)).2 (fun y h => show z (t y) ∈ maximalIdeal Λ from zt y ▸ map_nonunit _ y h)
    (hN (Ideal.pow_mem_pow (I := maximalIdeal U) m N)) (by rw [map_pow]; exact u.pow N)

end ArtinSoluble.L.Crys.CrystallineJets
