import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
import Gln.ArtinConjecture.AllFields.Chains.Kunneth
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.Cx
open Ch Lc Blk
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

namespace End
section
variable {Y Q : Type} [TopologicalSpace Q]

theorem finite_range {k : Q → W} (l : IsLocallyConstant k) (c : HasCompactSupport k) : (Set.range k).Finite :=
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  (c.isCompact_range l.continuous).finite_of_discrete

theorem mem_schwartzTensor_iff_locallyConstant [T2Space Q] {𝒮 : Submodule R (Y → W)} {k : Y × Q → W} :
    k ∈ schwartzTensor Q 𝒮 ↔ IsLocallyConstant (fun w y => k (y, w)) ∧ HasCompactSupport (fun w y => k (y, w)) ∧ ∀ w, (fun y => k (y, w)) ∈ 𝒮 := by
  refine ⟨fun h => ?_, fun ⟨l, c, m⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, hf, U, t, rfl⟩ := h
      refine ⟨?_, .intro t.compact fun w h => by simp [h]; rfl, fun w => ?_⟩
      · have o : IsClopen U := ⟨t.compact.isClosed, t.isOpen⟩
        convert ((LocallyConstant.const Q f).indicator o).isLocallyConstant with w y
        by_cases h : w ∈ U <;> simp [h]
      · by_cases h : w ∈ U <;> simp only [h, if_true, if_false]
        exacts [hf, 𝒮.zero_mem]
    | zero => exact ⟨.const 0, .zero, fun _ => 𝒮.zero_mem⟩
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, a.2.1.add b.2.1, fun w => 𝒮.add_mem (a.2.2 w) (b.2.2 w)⟩
    | smul r _ _ a => exact ⟨a.1.comp (r • ·), a.2.1.comp_left (smul_zero r), fun w => 𝒮.smul_mem r (a.2.2 w)⟩
  obtain ⟨κ, rfl⟩ : ∃ κ : Q → Y → W, k = fun z => κ z.2 z.1 := ⟨fun w y => k (y, w), rfl⟩
  convert_to (∑ f ∈ (finite_range (k := κ) l c).toFinset.erase 0, fun z : Y × Q => if κ z.2 = f then f z.1 else 0) ∈ schwartzTensor Q 𝒮
  · ext z; simp +contextual
  refine sum_mem fun f hf => ?_
  obtain ⟨ne, w, rfl⟩ : f ≠ 0 ∧ ∃ w, κ w = f := by simpa using hf
  exact Submodule.subset_span ⟨κ w, m w, {x | κ x = κ w}, ⟨c.of_isClosed_subset (l.isClosed_fiber _) fun x e => subset_tsupport κ (ne_of_eq_of_ne e ne),
    l.isOpen_fiber _, Set.subset_univ _⟩, by simp⟩
end

theorem continuous_partPair (T : Set (Pl K)) : Continuous (pm (n := n) T) := (continuous_part T).prodMap (continuous_part T)

variable (p S π) in
structure IsLevi (α : GA K n → R) (β : GA K 1 → R) (h : LeviBlockGroup n (Af K) → W) : Prop where
  mem : ∀ m, (fun a => α a • h (m * pm S (a, 1))) ∈ π
  eqv : ∀ m t, h (m * pm S (1, t)) = β t • h m
  inv : ∀ u ∈ (cong p K n).prod (cong p K 1), ∀ m, h (m * pm Sᶜ u) = h m
  smooth : ∀ᶠ x in 𝓝 1, ∀ m, h (x * m) = h m
  supp : ∃ C, IsCompact C ∧ ∀ m, pm Sᶜ m ∉ C → h m = 0

theorem IsLevi.zero {α β} : IsLevi p S π α β 0 :=
  ⟨fun _ => by simp only [Pi.zero_apply, smul_zero]; exact π.zero_mem, by simp, by simp, by simp, ∅, by simp⟩

theorem IsLevi.twist {α α' β β' h} (k : IsLevi p S π α β h) (ω : LeviBlockGroup n (Af K) →* Rˣ) (ha : ∀ a, α' a * ω (pm S (a, 1)) = α a)
    (hb : ∀ t, β' t = ω (pm S (1, t)) * β t) (hu : ∀ u ∈ (cong p K n).prod (cong p K 1), ω (pm Sᶜ u) = 1) (sm : ∀ᶠ x in 𝓝 1, ω x = 1) :
    IsLevi p S π α' β' fun m => (ω m : R) • h m where
  mem m := by convert π.smul_mem (ω m) (k.mem m) using 1; ext a; simp only [Pi.smul_apply, ← ha, map_mul, Units.val_mul]; module
  eqv m t := by simp only [k.eqv, hb, map_mul, Units.val_mul]; module
  inv u e m := by rw [k.inv u e, map_mul, hu u e, mul_one]
  smooth := (sm.and k.smooth).mono fun x e m => by rw [map_mul, e.1, e.2, one_mul]
  supp := k.supp.imp fun C c => ⟨c.1, fun m e => by rw [c.2 m e, smul_zero]⟩

variable (X S χ) in
def chr : GA K 1 →* Rˣ := χ⁻¹.comp ((part S).comp X.cls)
theorem chr_part (t) : chr X S χ (part S t) = chr X S χ t := by simp [chr, cls_part, part_part]
theorem chr_compl (t) : chr X S χ (part Sᶜ t) = 1 := by simp [chr, cls_part, part_part]

variable (p S) in
abbrev Lat : Type := GA K 1 ⧸ (cong p K 1).comap (part Sᶜ)
theorem lat_part (t : GA K 1) : ((part Sᶜ t : GA K 1) : Lat p S) = t := QuotientGroup.eq.2 (by simp [part_part])

variable (X χ) in
def delta (c : Lat p S) (t : GA K 1) : R := if (t : Lat p S) = c then chr X S χ t else 0

theorem expand {g : GA K 1 → W} (e : ∀ a t, g (a * part S t) = (chr X S χ t : R) • g a) (u : ∀ u ∈ cong p K 1, ∀ a, g (a * part Sᶜ u) = g a)
    (s : ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → g a = 0) : ∃ T : Finset (Lat p S), ∀ t, g t = ∑ c ∈ T, delta X χ c t • g (part Sᶜ c.out) := by
  obtain ⟨C, c, z⟩ := s
  have : DiscreteTopology (Lat p S) := QuotientGroup.discreteTopology (isOpen_cong.preimage (continuous_part Sᶜ))
  refine ⟨(c.image (QuotientGroup.continuous_mk : Continuous (_ : _ → Lat p S))).finite_of_discrete.toFinset, fun t => ?_⟩
  simp only [delta, ite_smul, zero_smul, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  split_ifs with m
  · rw [← e, ← u _ (Subgroup.mem_comap.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : Lat p S)))) (_ * _)]
    exact congrArg g (ga_ext fun v => by by_cases h : v ∈ S <;> simp [h])
  · exact z t fun k => m ⟨_, k, lat_part t⟩

variable [Algebra ℤ_[p] R]

theorem mem_flagged_rank_one_iff {g : GA K 1 → W} : (∀ x, (fun a => g (x * part S a)) ∈ X.principalSeriesAt W S fun _ : Fin 1 => χ) ↔
    ∀ a t, g (a * part S t) = (chr X S χ t : R) • g a := by
  have w (t) : X.wt S (fun _ : Fin 1 => χ) t = chr X S χ (X.nat (Cx.diag t)) := by simp [Side.wt, chr, cls_nat, det_diag]
  refine ⟨fun h a t => ?_, fun h x c t tr a => ?_⟩
  · have d (g : GA K 1) : Cx.diag (fun _ => g.det) = g := Units.ext (Matrix.ext (by simp [val_diag]))
    simpa only [w, d, X.nat_nat, one_mul, part_part, Set.inter_self, map_one, mul_one] using h a _ (fun _ => (X.nat t).det) (fun _ _ _ => rfl) 1
  · obtain rfl : c = X.nat (Cx.diag t) := Units.ext (Matrix.ext fun i j => tr i j (by omega))
    simp only [map_mul, ← mul_assoc, h, chr_part, w]

theorem delta_mem (h : IsChar p S fun _ : Fin 1 => χ) (c : Lat p S) : delta X χ c ∈ X.ps R S fun _ : Fin 1 => χ := by
  have key (a t) (m : part Sᶜ t ∈ cong p K 1) : delta X χ c (a * t) = (chr X S χ t : R) • delta X χ c a := by
    have : ((a * t : GA K 1) : Lat p S) = a := QuotientGroup.mk_mul_of_mem _ m
    simp [delta, this, mul_comm]
  refine ⟨mem_flagged_rank_one_iff.2 fun a t => by rw [key _ _ (by simp [part_part]), chr_part], fun u m a => ?_, ?_, ?_⟩
  · rw [key _ _ (part_mem_cong _ (part_mem_cong _ m)), chr_compl]; simp
  · filter_upwards [isOpen_cong.mem_nhds (cong p K 1).one_mem, ((h.smooth 0).comp_continuous (continuous_cls (N := 1) X)).eventually_eq 1] with x m e a
    rw [show x * a = a * x from Units.ext (Matrix.ext (by simp [Matrix.mul_apply, mul_comm])), key _ _ (part_mem_cong _ m)]
    simp only [Function.comp_apply, map_one] at e
    simp [chr, e]
  · obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨_, (isCompact_cong (p := p)).image (continuous_const_mul (part Sᶜ c)), fun a m => if_neg fun e => m ⟨_, Subgroup.mem_comap.1 (QuotientGroup.eq.1 e.symm), by simp⟩⟩

variable (X S π χ) in
abbrev leviSpan : Submodule R (LeviBlockGroup n (Af K) → W) :=
  .span R {h | ∃ f ∈ coef S (cong p K n) π, ∃ g ∈ X.ps R S fun _ : Fin 1 => χ, h = fun a => g a.2 • f a.1}

theorem mem_leviSpan (c : IsChar p S fun _ : Fin 1 => χ) {h} : h ∈ leviSpan X S π χ ↔ IsLevi p S π 1 (chr X S χ ·) h := by
  refine ⟨fun m => ?_, fun k => ?_⟩
  · induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨f, ⟨f₁, f₂, f₃, C, c, z⟩, g, ⟨g₁, g₂, g₃, C', c', z'⟩, rfl⟩ := m
      refine ⟨fun m => ?_, fun m t => by simp [partPair_apply, mem_flagged_rank_one_iff.1 g₁, mul_smul], fun u e m => by simp [partPair_apply, f₂ _ e.1, g₂ _ e.2],
        (f₃.prod_nhds g₃).mono fun x e m => by simp [e.1, e.2], _, c.prod c', fun m e => ?_⟩
      · simpa [partPair_apply, Pi.smul_def] using π.smul_mem (g m.2) (f₁ m.1)
      · exact (not_and_or.1 e).elim (fun e => by simp [z m.1 e]) fun e => by simp [z' m.2 e]
    | zero => exact .zero
    | add _ _ _ _ a b =>
      obtain ⟨C, c, z⟩ := a.supp
      obtain ⟨C', c', z'⟩ := b.supp
      exact ⟨fun m => by simp only [Pi.add_apply, smul_add]; exact π.add_mem (a.mem m) (b.mem m), by simp [a.eqv, b.eqv],
        fun u e => by simp [a.inv u e, b.inv u e], (a.smooth.and b.smooth).mono fun x e m => by simp [e.1, e.2], _, c.union c',
        fun m e => by simp [z m (e ∘ .inl), z' m (e ∘ .inr)]⟩
    | smul r _ _ a =>
      exact ⟨fun m => by simpa [Pi.smul_def] using π.smul_mem r (a.mem m), fun m t => by simp only [Pi.smul_apply, a.eqv, smul_comm r],
        fun u e => by simp [a.inv u e], a.smooth.mono fun x e m => by simp [e], a.supp.imp fun C c => ⟨c.1, fun m e => by simp [c.2 m e]⟩⟩
  obtain ⟨C, hC, z⟩ := k.supp
  obtain ⟨T, e⟩ := expand (X := X) (S := S) (χ := χ) (g := fun t a => h (a, t)) (fun x t => funext fun a => by simpa [partPair_apply] using k.eqv (a, x) t)
    (fun u m x => funext fun a => by simpa [partPair_apply] using k.inv (1, u) ⟨one_mem _, m⟩ (a, x))
    ⟨_, hC.image continuous_snd, fun t m => funext fun a => z _ fun e => m ⟨_, e, rfl⟩⟩
  have mem (t) : (fun a => h (a, t)) ∈ coef S (cong p K n) π := ⟨fun x => by simpa [partPair_apply] using k.mem (x, t),
    fun u m a => by simpa [partPair_apply] using k.inv (u, 1) ⟨m, one_mem _⟩ (a, t), k.smooth.curry_nhds.mono fun x e a => by simpa using e.self_of_nhds (a, t),
    _, hC.image continuous_fst, fun a m => z _ fun e => m ⟨_, e, rfl⟩⟩
  convert (leviSpan X S π χ).sum_mem (t := T) fun l _ => Submodule.subset_span ⟨_, mem (part Sᶜ l.out), _, delta_mem c l, rfl⟩
  ext m; simpa using congrFun (e m.2) m.1

theorem valid_levi : (X.leviSys S π χ 𝓘).Valid := by
  have v : (X.low S π 𝓘).Valid := X.valid_sys
  have w : (X.one S χ).Valid := X.valid_sys
  have lin (γ) : IsLinearMap R ((X.leviSys S π χ 𝓘).ρ γ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have anti ⦃t s⦄ (ne : t ≠ []) (le : t ⊆ s) : (X.leviSys S π χ 𝓘).null s ≤ (X.leviSys S π χ 𝓘).null t := fun h m a =>
    v.null_anti (by simpa using ne) (List.map_subset Prod.fst le) (x := fun x => h (x, a.2)) (fun x => m (x, a.2)) a.1
  have act (γ s h) (m : h ∈ (X.leviSys S π χ 𝓘).null s) : (X.leviSys S π χ 𝓘).ρ γ h ∈ (X.leviSys S π χ 𝓘).null (s.map ((X.leviSys S π χ 𝓘).act γ)) :=
    fun a ha => v.null_act γ.1 (s.map Prod.fst) (fun x => h (x, (X.emb γ.2)⁻¹ * a.2)) (fun x => m (x, _)) a.1 (by rw [List.map_map] at ha ⊢; exact ha)
  refine ⟨fun i => Prod.ext (v.act_one _) (w.act_one _), fun _ _ _ => Prod.ext (v.act_mul ..) (w.act_mul ..),
    fun γ i e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e)), lin,
    fun h => funext fun a => congrArg h (by simp), fun γ δ h => funext fun a => congrArg h (by simp [← mul_assoc]),
    fun t s ne le => sup_le_sup_left (anti ne le) _, anti, fun γ s => ?_, act⟩
  refine (sup_le (Submodule.span_le.2 ?_) fun h m => Submodule.mem_sup_right (act γ s h m) :
    _ ≤ ((X.leviSys S π χ 𝓘).sub (s.map ((X.leviSys S π χ 𝓘).act γ))).comap ((lin γ).mk' _))
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, v.sub_act γ.1 [] f hf, _, w.sub_act γ.2 [] g hg, rfl⟩)

variable (R W) in
def box (Y Y' : Type) : (Y → W) →ₗ[R] (Y' → R) →ₗ[R] Y × Y' → W := .mk₂ R (fun f g a => g a.2 • f a.1) (fun _ _ _ => funext fun _ => smul_add ..)
  (fun _ _ _ => funext fun _ => smul_comm ..) (fun _ _ _ => funext fun _ => add_smul ..) fun _ _ _ => funext fun _ => mul_smul ..

theorem exists_stalk {Y Y' ι : Type} (A : Submodule R (Y → W)) (B Z' : Submodule R (Y' → R)) (Z : Set Y) (hZ : Z' = ⊥) (C : Submodule R (Y × Y' → W))
    (hC : C = .span R {h | ∃ f ∈ A, ∃ g ∈ B, h = box R W Y Y' f g} ⊔ vanish R W {a | a.1 ∈ Z}) (e : ι → B) (y : ι → Y')
    (dual : ∀ i j, (e i).1 (y j) = if j = i then 1 else 0) (sp : ∀ g, g ∈ Submodule.span R (.range e)) :
    ∃ E : (A ⧸ (vanish R W Z).comap A.subtype) ⊗[R] (B ⧸ Z'.comap B.subtype) ≃ₗ[R] C ⧸ (vanish R W {a : Y × Y' | a.1 ∈ Z}).comap C.subtype,
      ∀ (f : A) (g : B), ∃ m : box R W Y Y' f g ∈ C, E (Submodule.Quotient.mk f ⊗ₜ Submodule.Quotient.mk g) = Submodule.Quotient.mk ⟨_, m⟩ := by
  have m (f : A) (g : B) : box R W Y Y' f g ∈ C := hC.ge (Submodule.mem_sup_left (Submodule.subset_span ⟨_, f.2, _, g.2, rfl⟩))
  let μ : A →ₗ[R] B →ₗ[R] C := .mk₂ R (fun f g => ⟨_, m f g⟩) (by simp) (by simp) (by simp) (by simp)
  have hμ (f g a) : (μ f g).1 a = g.1 a.2 • f.1 a.1 := rfl
  let q := ((vanish R W {a : Y × Y' | a.1 ∈ Z}).comap C.subtype).mkQ
  have hq (c) : q c = 0 ↔ ∀ a, a.1 ∈ Z → c.1 a = 0 := Submodule.Quotient.mk_eq_zero _
  obtain ⟨E, hE⟩ : ∃ E : (A ⧸ (vanish R W Z).comap A.subtype) ⊗[R] (B ⧸ Z'.comap B.subtype) →ₗ[R] _,
      ∀ f g, E (Submodule.Quotient.mk f ⊗ₜ Submodule.Quotient.mk g) = q (μ f g) :=
    ⟨TensorProduct.lift ((μ.compr₂ q).liftQ₂ _ _ (fun f h => LinearMap.ext fun g => (hq (μ f g)).2 fun a ha => smul_eq_zero_of_right _ (h _ ha))
      fun g h => LinearMap.ext fun f => (hq (μ f g)).2 fun a _ => smul_eq_zero_of_left (congrFun (hZ.le h) _) _), fun _ _ => rfl⟩
  refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun z h => ?_, ?_⟩, fun f g => ⟨m f g, hE f g⟩⟩
  · obtain ⟨c, rfl⟩ : z ∈ LinearMap.range (Finsupp.lsum R fun i => (TensorProduct.mk R _ _).flip (Submodule.Quotient.mk (e i)) ∘ₗ Submodule.mkQ _) := by
      refine z.induction_on (zero_mem _) (fun f g => ?_) fun _ _ => add_mem
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ f
      obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ g
      refine (Submodule.span_le (p := .comap (TensorProduct.mk R _ _ (Submodule.mkQ _ f) ∘ₗ Submodule.mkQ _) (LinearMap.range _))).2 ?_ (sp g)
      exact Set.range_subset_iff.2 fun i => ⟨.single i f, by simp⟩
    simp only [Finsupp.lsum_apply, Finsupp.sum, map_sum, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, Submodule.mkQ_apply, hE] at h ⊢
    rw [← map_sum, hq] at h
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(Submodule.Quotient.mk_eq_zero _ (x := c i)).2 fun a ha => by simpa [hμ, dual, Finsupp.mem_support_iff.1 hi] using h (a, y i) ha, TensorProduct.zero_tmul]
  · have : C ≤ ((LinearMap.range E).comap q).map C.subtype := hC.trans_le <| sup_le
      (Submodule.span_le.2 fun _ ⟨f, hf, g, hg, e⟩ => ⟨μ ⟨f, hf⟩ ⟨g, hg⟩, ⟨_, hE _ _⟩, e.symm⟩)
      fun c hc => ⟨⟨c, hC.ge (Submodule.mem_sup_right hc)⟩, ⟨0, (map_zero _).trans ((hq _).2 (by exact hc)).symm⟩, rfl⟩
    rintro ⟨c⟩
    obtain ⟨c', h, e⟩ := this c.2
    obtain rfl := Subtype.ext e
    exact h

theorem alexanderWhitney_eq_sum₂ {I : Type} (m : List I → List I → W) (s) : Shuffle.AlexanderWhitney m s = ∑ k ∈ Finset.range s.length, m (s.take (k + 1)) (s.drop k) := by
  induction s generalizing m with
  | nil => rfl
  | cons x s ih => rw [Shuffle.AlexanderWhitney, ih, List.length_cons, Finset.sum_range_succ', add_comm]; rfl
end End

open End in
theorem Side.IsStep.kunneth [Algebra ℤ_[p] R] (h : X.IsStep S π χ 𝓘) :
    (X.leviSys S π χ 𝓘).Valid ∧ X.IsAlexanderWhitney₂ S π χ 𝓘 (X.leviAlexanderWhitney₂ S π χ 𝓘) ∧ Ch.IsEquiv R 0 (X.leviAlexanderWhitney₂ S π χ 𝓘) := by
  have v : (X.low S π 𝓘).Valid := X.valid_sys
  have w : (X.one S χ).Valid := X.valid_sys
  let δ (c : Lat p S) : X.ps R S fun _ : Fin 1 => χ := ⟨_, delta_mem h.toIsChar c⟩
  have sp (g) : g ∈ Submodule.span R (.range δ) := by
    obtain ⟨T, e⟩ := End.expand (mem_flagged_rank_one_iff.1 g.2.1) g.2.2.1 g.2.2.2.2
    convert (Submodule.span R (.range δ)).sum_smul_mem (t := T) (fun c => g.1 (part Sᶜ c.out)) fun c _ => Submodule.subset_span ⟨c, rfl⟩
    ext t; simp [e t, δ, mul_comm]
  have u := KunnethModels.univ_diag (Θ := X.leviSys S π χ 𝓘) v w valid_levi (box R W _ _) (fun _ => rfl) (fun _ _ _ => rfl) fun r _ =>
    exists_stalk (coef S (cong p K n) π) _ ((X.one S χ).null (r.map Prod.snd)) (X.alive (X.allow S 𝓘) (r.map Prod.fst))
      ((Submodule.eq_bot_iff _).2 fun g m => funext fun t => m t fun _ _ => .inr (.inr trivial)) _ rfl δ (fun c => part Sᶜ c.out)
      (fun i j => by simp [δ, delta, lat_part, chr_compl]) sp
  obtain ⟨F, e, hF⟩ := (KunnethModels.chain_alexanderWhitney _ _).isEquiv v w (KunnethModels.chain_eilenbergZilber _ _) u (KunnethModels.univ_pair v w)
  have aw : X.IsAlexanderWhitney₂ S π χ 𝓘 F := by
    rintro (_ | ⟨x, r⟩) f hf g hg
    · simp
    refine (hF ⟨x, r⟩ f hf g hg).trans ?_
    rw [Shuffle.map_alexanderWhitney₂, alexanderWhitney_eq_sum₂]
    exact Finset.sum_congr rfl fun k _ => Models.ev_b₂ (fun s t => (X.low S π 𝓘).of s f ⊗ₜ[R] (X.one S χ).of t g) (by simp) (by simp) _ _
  have aw' : X.IsAlexanderWhitney₂ S π χ 𝓘 (X.leviAlexanderWhitney₂ S π χ 𝓘) := Classical.epsilon_spec ⟨F, aw⟩
  suffices k : X.leviAlexanderWhitney₂ S π χ 𝓘 = F from ⟨valid_levi, aw', k ▸ e⟩
  refine Sys.hom_ext fun r _ a ha => ?_
  obtain ⟨a, m, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
  have l := (X.leviSys S π χ 𝓘).isCo_of.lin r
  rw [l.add _ (Submodule.mem_sup_left m) _ (Submodule.mem_sup_right hz), Sys.of_null (a := z) hz, add_zero]
  clear ha
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, hf, g, hg, rfl⟩ := m; rw [aw r f hf g hg, aw' r f hf g hg]
  | zero => simp
  | add _ _ a b e e' => rw [l.add _ (Submodule.mem_sup_left a) _ (Submodule.mem_sup_left b), map_add, map_add, e, e']
  | smul c _ a e => rw [l.smul c _ (Submodule.mem_sup_left a), LinearMap.map_smul, LinearMap.map_smul, e]

end ArtinAllFields.Cx
