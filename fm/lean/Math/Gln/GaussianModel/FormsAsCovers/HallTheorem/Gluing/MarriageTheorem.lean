import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.HallVariants

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent RamanujanBound Filter Topology

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [OpField R] {B : Type} [Ring B] (α β : B →+* R) {S : Set Site} {J K : Type} [Finite J] [Finite K] {ε : ℝ}

def Shares (S : Set Site) : Prop := ∀ x, Lies Sᶜ x → ∃ b, α b = x ∧ β b = x

def Forbids (p q : R) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (a : ι → B) (b : κ → ι → B) (k : ι → R) (l : κ → R),
  p = ∑ i, α (a i) * k i ∧ (∀ j, ∑ i, α (b j i) * k i = 0) ∧ ∀ i, q * β (a i) = ∑ j, l j * β (b j i)

variable {α β}

theorem Forbids.tendsto {p q : R} (h : Forbids α β p q) {I : Type*} {F : Filter I} {ψ : I → R}
    (t : ∀ b, Tendsto (fun n => ψ n * α b - β b * ψ n) F (𝓝 0)) : Tendsto (fun n => q * ψ n * p) F (𝓝 0) := by
  obtain ⟨ι, κ, _, _, a, b, k, l, rfl, z, e⟩ := h
  have := (tendsto_finsetSum .univ fun i _ => ((t (a i)).const_mul q).mul_const (k i)).sub
    (tendsto_finsetSum .univ fun j _ => tendsto_finsetSum .univ fun i _ => ((t (b j i)).const_mul (l j)).mul_const (k i))
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_self] at this
  refine this.congr fun n => ?_
  have z (j) : ∑ i, l j * ψ n * α (b j i) * k i = 0 := by simp [mul_assoc, ← Finset.mul_sum, z]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← mul_assoc, e, z, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp

namespace Glue

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] [IsSplit C] {X : C}

theorem exists_forbids (ρ : R →+* End X) (bij : Function.Bijective (act ρ)) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → B) (b : Matrix κ ι B) (p q : R) :
    ∃ p' q', Forbids α β p' q' ∧ RamanujanBound.rank (act ρ (p - p')) ≤ RamanujanBound.rank (act ρ p ≫ cokernel.π (solved (ρ.comp α) a b)) ∧
      RamanujanBound.rank (act ρ (q - q')) ≤ RamanujanBound.rank (solved (ρ.comp β) a b ≫ act ρ q) := by
  have e (γ : B →+* R) (x) : act (ρ.comp γ) x = act ρ (γ x) := rfl
  choose un hu using bij.2
  obtain ⟨g, hg⟩ := IsSplit.regular (solved (ρ.comp α) a b)
  obtain ⟨g', hg'⟩ := IsSplit.regular (solved (ρ.comp β) a b)
  obtain ⟨m, hm⟩ := IsSplit.regular (mat (ρ.comp β) b)
  have col (x : ι → B) : act ρ (∑ i, α (x i) * un ((act ρ p ≫ g ≫ kernel.ι _) ≫ biproduct.π _ i)) = act ρ p ≫ g ≫ solved (ρ.comp α) x b := by
    simp [solved, biproduct.desc_eq, Preadditive.comp_sum, -act_comp, ← act_comp, hu, e]
  refine ⟨_, un ((𝟙 _ - g' ≫ solved _ a b) ≫ act ρ q), ⟨ι, κ, ‹_›, ‹_›, a, b, fun i => un ((act ρ p ≫ g ≫ kernel.ι _) ≫ biproduct.π _ i),
    fun j => un (biproduct.ι (fun _ => X) j ≫ m ≫ (biproduct.desc fun i => act (ρ.comp β) (a i)) ≫ (𝟙 _ - g' ≫ solved _ a b) ≫ act ρ q), rfl,
    fun j => bij.1 ?_, fun i => bij.1 ?_⟩, ?_, ?_⟩
  · rw [col, solved, ← biproduct.matrix_π (g := fun _ => X) (fun i j => act (ρ.comp α) (b j i)) j]
    exact (_ ≫= _ ≫= kernel.condition_assoc (mat (ρ.comp α) b) _).trans (by simp)
  · have z : solved (ρ.comp β) a b ≫ (𝟙 _ - g' ≫ solved _ a b) ≫ act ρ q = 0 := by simp [reassoc_of% hg']
    generalize (𝟙 _ - g' ≫ solved _ a b) ≫ act ρ q = u at z
    have z := biproduct.ι (fun _ => X) i ≫= kernel.lift (mat (ρ.comp β) b) (𝟙 _ - mat (ρ.comp β) b ≫ m) (by simp [hm]) ≫= z
    simp only [solved, Category.assoc, kernel.lift_ι_assoc] at z
    simpa [sub_eq_zero, mat, biproduct.lift_eq, Preadditive.sum_comp, -act_comp, ← act_comp, hu, e] using z
  · rw [map_sub, col]
    refine le_of_eq_of_le (congrArg RamanujanBound.rank ?_) (rank_comp_le_left _ (cokernel.desc _ (𝟙 _ - g ≫ solved _ a b) (by simp [hg])))
    simp
  · simpa [hu] using rank_comp_le_right g' _

variable (R) in
noncomputable def own : R →+* End (Space.W (Scalar R) R) := (Space.op (Scalar R)).toRingEquiv.toRingHom

@[simp] theorem rank_act_self (x : R) : RamanujanBound.rank (act (own R) x) = ‖x‖ := Space.rank_op x

theorem exists_replacement [IsHard (lin R)] (c : S.Countable) (h : Shares α β S) (b : J → B) (p q : K → R) (pos : 0 < ε) :
    ∃ (g : Common.{1} ℤ (Space (Scalar R) R) (Space (Scalar R) R)) (τ : _), IsGenericMap ((own R).comp α) ((own R).comp β) g.J.toFunctor g.J'.toFunctor τ ∧
      ∃ ψ : R, (∀ j, ‖ψ * α (b j) - β (b j) * ψ‖ ≤ ε) ∧
        ∀ k, RamanujanBound.rank (g.J.map (act (own R) (p k)) ≫ τ ≫ g.J'.map (act (own R) (q k))) ≤ ‖q k * ψ * p k‖ + ε := by
  obtain ⟨g, τ, gen⟩ := exists_genericMap_int ((own R).comp α) ((own R).comp β)
  have := hall_two_hom (mapAction (own R) g.J.toFunctor) (mapAction (own R) g.J'.toFunctor) (by rw [len_obj g.J.toFunctor, len_obj g.J'.toFunctor]) c (φ := τ)
    (fun x l => by obtain ⟨b, rfl, e⟩ := h x l; exact (gen.comm b).trans (congrArg (fun x => τ ≫ g.J'.map (act (own R) x)) e)) _ _ (fun j => gen.comm (b j)) p q pos
  simp only [len_obj g.J.toFunctor, Space.len_W, one_mul] at this
  exact ⟨g, τ, gen, this⟩

end Glue

open Glue

variable [IsHard (lin R)]

theorem marriage (c : S.Countable) (h : Shares α β S) (b : J → B) (p q : K → R) (r : K → ℝ)
    (far : ∀ k p' q', Forbids α β p' q' → r k ≤ ‖p k - p'‖ + ‖q k - q'‖) (pos : 0 < ε) :
    ∃ ψ : R, (∀ j, ‖ψ * α (b j) - β (b j) * ψ‖ ≤ ε) ∧ ∀ k, r k ≤ ‖q k * ψ * p k‖ + ε := by
  obtain ⟨g, τ, gen, ψ, comm, le⟩ := exists_replacement c h b p q pos
  refine ⟨ψ, comm, fun k => (gen.le_rank _ _ fun a b => ?_).trans (le k)⟩
  obtain ⟨p', q', f, x, y⟩ := exists_forbids (α := α) (β := β) (own R) (Space.op (Scalar R)).bijective a b (p k) (q k)
  rw [rank_act_self] at x y
  exact (far k _ _ f).trans (add_le_add x y)

theorem near_iso_of_ranks (c : S.Countable) (h : Shares α β S) (same : ∀ b, ‖α b‖ = ‖β b‖) (b : J → B) (pos : 0 < ε) :
    ∃ ψ : R, (∀ j, ‖ψ * α (b j) - β (b j) * ψ‖ ≤ ε) ∧ 1 ≤ ‖ψ‖ + ε := by
  have mem {x} (l : Lies Sᶜ x) : (x, x) ∈ (α.prod β).range := (h x l).imp fun _ e => Prod.ext e.1 e.2
  obtain ⟨g, τ, gen, ψ, comm, le⟩ := exists_replacement (α := (RingHom.fst R R).comp (α.prod β).range.subtype)
    (β := (RingHom.snd R R).comp (α.prod β).range.subtype) c (fun x l => ⟨⟨_, mem l⟩, rfl, rfl⟩) (fun j => (α.prod β).rangeRestrict (b j)) (fun _ : Unit => 1) 1 pos
  have : IsIso τ := gen.isIso_of_spectators (fun μ _ _ _ ι _ x => by
    obtain ⟨e, l, mul, sum, k⟩ := exists_fresh_units c μ (Sum.elim (fun i => (x i).1.1) fun i => (x i).1.2)
    refine ⟨fun i j => ⟨_, mem (l i j)⟩, fun i j k l => ?_, ?_, fun i j n => Subtype.ext (Prod.ext (k i j (.inl n)) (k i j (.inr n)))⟩
    · split <;> ext <;> simp [*]
    · ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum]) (by rintro ⟨_, x, rfl⟩; exact (rank_act_self _).trans ((same x).trans (rank_act_self _).symm))
  exact ⟨ψ, comm, by simpa [rank_of_mono τ, len_obj g.J.toFunctor] using le ()⟩

end FormsAsCovers.Hall
