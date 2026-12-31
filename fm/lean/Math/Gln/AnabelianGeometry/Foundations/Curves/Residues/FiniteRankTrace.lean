import Mathlib

noncomputable section
namespace PadicSections.G.FiniteRankTrace₂
open LinearMap
variable {k V U W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

def HasFiniteRank₂ (a : V →ₗ[k] U) : Prop := FiniteDimensional k (range a)
def ft (T : V →ₗ[k] V) : k := trace k (range T) (T.rangeRestrict ∘ₗ (range T).subtype)

theorem HasFiniteRank₂.of_le {a : V →ₗ[k] U} (R : Submodule k U) [FiniteDimensional k R] (h : ∀ x, a x ∈ R) : HasFiniteRank₂ a :=
  Submodule.finiteDimensional_of_le (S₂ := R) (by rintro _ ⟨x, rfl⟩; exact h x)
theorem HasFiniteRank₂.left {a : V →ₗ[k] U} (h : HasFiniteRank₂ a) (b : U →ₗ[k] W) : HasFiniteRank₂ (b ∘ₗ a) := by
  have : FiniteDimensional k (range a) := h
  exact HasFiniteRank₂.of_le ((range a).map b) fun x => ⟨a x, ⟨x, rfl⟩, rfl⟩
theorem HasFiniteRank₂.right {a : V →ₗ[k] U} (h : HasFiniteRank₂ a) (b : W →ₗ[k] V) : HasFiniteRank₂ (a ∘ₗ b) := by
  have : FiniteDimensional k (range a) := h
  exact HasFiniteRank₂.of_le (range a) fun x => ⟨b x, rfl⟩
theorem HasFiniteRank₂.cod {a : V →ₗ[k] U} (h : HasFiniteRank₂ a) (R : Submodule k U) (hR : ∀ x, a x ∈ R) :
    HasFiniteRank₂ (a.codRestrict R hR) := by
  obtain ⟨b, hb⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  have e : a.codRestrict R hR = b ∘ₗ a := by
    ext1 x; exact (LinearMap.congr_fun hb ⟨a x, hR x⟩).symm
  rw [e]; exact h.left b
theorem HasFiniteRank₂.add {a b : V →ₗ[k] U} (h : HasFiniteRank₂ a) (h' : HasFiniteRank₂ b) : HasFiniteRank₂ (a + b) := by
  have : FiniteDimensional k (range a) := h
  have : FiniteDimensional k (range b) := h'
  exact HasFiniteRank₂.of_le (range a ⊔ range b) fun x => Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
theorem HasFiniteRank₂.smul {a : V →ₗ[k] U} (h : HasFiniteRank₂ a) (c : k) : HasFiniteRank₂ (c • a) := by
  have : FiniteDimensional k (range a) := h
  exact HasFiniteRank₂.of_le (range a) fun x => Submodule.smul_mem _ c ⟨x, rfl⟩
theorem HasFiniteRank₂.zero : HasFiniteRank₂ (0 : V →ₗ[k] U) := HasFiniteRank₂.of_le ⊥ fun _ => by simp
theorem HasFiniteRank₂.sum {ι : Type} (S : Finset ι) (a : ι → V →ₗ[k] U) (h : ∀ i, HasFiniteRank₂ (a i)) : HasFiniteRank₂ (∑ i ∈ S, a i) :=
  Finset.sum_induction _ _ (fun _ _ => HasFiniteRank₂.add) HasFiniteRank₂.zero fun i _ => h i

theorem ft_comp_eq_trace_comp [FiniteDimensional k W] (a : V →ₗ[k] W) (b : W →ₗ[k] V) :
    ft (b ∘ₗ a) = trace k W (a ∘ₗ b) := by
  have : FiniteDimensional k (range (b ∘ₗ a)) :=
    HasFiniteRank₂.left (HasFiniteRank₂.of_le (a := a) ⊤ fun _ => trivial) b
  let b' : range a →ₗ[k] range (b ∘ₗ a) :=
    (b ∘ₗ (range a).subtype).codRestrict _ (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  have e1 : (b ∘ₗ a).rangeRestrict ∘ₗ (range (b ∘ₗ a)).subtype =
      b' ∘ₗ (a.rangeRestrict ∘ₗ (range (b ∘ₗ a)).subtype) := by ext; rfl
  have e2 : (a.rangeRestrict ∘ₗ (range (b ∘ₗ a)).subtype) ∘ₗ b' =
      (a.rangeRestrict ∘ₗ b) ∘ₗ (range a).subtype := by ext; rfl
  have e3 : (range a).subtype ∘ₗ (a.rangeRestrict ∘ₗ b) = a ∘ₗ b := by ext; rfl
  unfold ft
  rw [e1, trace_comp_comm', e2, trace_comp_comm', e3]

theorem ft_comp_comm {a : V →ₗ[k] U} (h : HasFiniteRank₂ a) (b : U →ₗ[k] V) : ft (b ∘ₗ a) = ft (a ∘ₗ b) := by
  have : FiniteDimensional k (range a) := h
  have e1 : b ∘ₗ a = (b ∘ₗ (range a).subtype) ∘ₗ a.rangeRestrict := by ext; rfl
  have e2 : a ∘ₗ b = (range a).subtype ∘ₗ (a.rangeRestrict ∘ₗ b) := by ext; rfl
  rw [e1, ft_comp_eq_trace_comp, e2, ft_comp_eq_trace_comp]; rfl

theorem ft_eq_trace_codRestrict (T : V →ₗ[k] V) (R : Submodule k V) [FiniteDimensional k R] (h : ∀ x, T x ∈ R) :
    ft T = trace k R (T.codRestrict R h ∘ₗ R.subtype) := by
  rw [← ft_comp_eq_trace_comp]; rfl

theorem finiteRankTrace_add {a b : V →ₗ[k] V} (h : HasFiniteRank₂ a) (h' : HasFiniteRank₂ b) : ft (a + b) = ft a + ft b := by
  have : FiniteDimensional k (range a) := h
  have : FiniteDimensional k (range b) := h'
  rw [ft_eq_trace_codRestrict a (range a ⊔ range b) fun x => Submodule.mem_sup_left ⟨x, rfl⟩,
    ft_eq_trace_codRestrict b (range a ⊔ range b) fun x => Submodule.mem_sup_right ⟨x, rfl⟩,
    ft_eq_trace_codRestrict (a + b) (range a ⊔ range b) fun x => Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩, ← map_add]
  rfl
theorem finiteRankTrace_smul₂ {a : V →ₗ[k] V} (h : HasFiniteRank₂ a) (c : k) : ft (c • a) = c * ft a := by
  have : FiniteDimensional k (range a) := h
  rw [ft_eq_trace_codRestrict a (range a) fun x => ⟨x, rfl⟩,
    ft_eq_trace_codRestrict (c • a) (range a) fun x => Submodule.smul_mem _ c ⟨x, rfl⟩, ← smul_eq_mul, ← map_smul]
  rfl
theorem finiteRankTrace_zero₂ : ft (0 : V →ₗ[k] V) = 0 := by
  have := finiteRankTrace_smul₂ (HasFiniteRank₂.zero (k := k) (V := V) (U := V)) 0
  simpa using this
theorem finiteRankTrace_sum {ι : Type} (S : Finset ι) (a : ι → V →ₗ[k] V) (h : ∀ i, HasFiniteRank₂ (a i)) :
    ft (∑ i ∈ S, a i) = ∑ i ∈ S, ft (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finiteRankTrace_zero₂]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, finiteRankTrace_add (h i) (HasFiniteRank₂.sum S a h), ih]

theorem ft_commutator_comp_eq_zero (R : Submodule k V) (f g Q : V →ₗ[k] V) (hfg : ∀ x, f (g x) = g (f x))
    (hf : ∀ x ∈ R, f x ∈ R) (hg : ∀ x ∈ R, g x ∈ R) (hQ : ∀ x, Q x ∈ R)
    (h1 : HasFiniteRank₂ ((Q - LinearMap.id) ∘ₗ R.subtype)) (h2 : HasFiniteRank₂ (Q ∘ₗ g - g ∘ₗ Q)) :
    ft ((Q ∘ₗ g - g ∘ₗ Q) ∘ₗ f) = 0 := by
  have hT : ∀ x, ((Q ∘ₗ g - g ∘ₗ Q) ∘ₗ f) x ∈ R := fun x => R.sub_mem (hQ _) (hg _ (hQ _))
  have hF : ∀ x, ((Q - LinearMap.id) ∘ₗ R.subtype) x ∈ R := fun x => R.sub_mem (hQ _) x.2
  have hF' := (h1.cod R hF).right (f.restrict hf)
  have e1 : (Q ∘ₗ g - g ∘ₗ Q) ∘ₗ f = R.subtype ∘ₗ codRestrict R _ hT := by ext; rfl
  have e2 : codRestrict R _ hT ∘ₗ R.subtype = (codRestrict R _ hF ∘ₗ f.restrict hf) ∘ₗ g.restrict hg +
      (-1 : k) • (g.restrict hg ∘ₗ (codRestrict R _ hF ∘ₗ f.restrict hf)) := by
    ext x
    simp [hfg]
  rw [e1, ft_comp_comm ((h2.right f).cod R hT), e2, finiteRankTrace_add (hF'.right _) ((hF'.left _).smul _),
    finiteRankTrace_smul₂ (hF'.left _), ft_comp_comm hF']
  ring

theorem ft_sub_comp_eq_trace [FiniteDimensional k W] (R : Submodule k V) (f p p' : V →ₗ[k] V) (r : R →ₗ[k] W)
    (hr : Function.Surjective r) (fb : W →ₗ[k] W) (hf : ∀ x ∈ R, f x ∈ R)
    (hfb : ∀ x : R, r ⟨f x, hf x x.2⟩ = fb (r x)) (hp : ∀ x, p x ∈ R) (hp1 : ∀ x ∈ R, p x = x)
    (hp' : ∀ x, p' x ∈ R) (hp0 : ∀ x, r ⟨p' x, hp' x⟩ = 0) (hp2 : ∀ x : R, r x = 0 → p' x = x)
    (h2 : HasFiniteRank₂ (p - p')) : ft ((p - p') ∘ₗ f) = trace k W fb := by
  obtain ⟨s, hs⟩ := r.exists_rightInverse_of_surjective (range_eq_top.2 hr)
  have hs' : ∀ y, r (s y) = y := fun y => LinearMap.congr_fun hs y
  have hT : ∀ x, ((p - p') ∘ₗ f) x ∈ R := fun x => R.sub_mem (hp _) (hp' _)
  have e1 : (p - p') ∘ₗ f = R.subtype ∘ₗ codRestrict R _ hT := by ext; rfl
  let q : R →ₗ[k] R := LinearMap.id - p'.restrict fun x _ => hp' x
  have e2 : codRestrict R _ hT ∘ₗ R.subtype = (q ∘ₗ s) ∘ₗ (r ∘ₗ f.restrict hf) := by
    ext x
    have := hp2 (⟨f x, hf x x.2⟩ - s (r ⟨f x, hf x x.2⟩)) (by rw [map_sub, hs', sub_self])
    simp only [AddSubgroupClass.coe_sub, map_sub] at this
    show p (f x) - p' (f x) = (s (r ⟨f x, hf x x.2⟩) : V) - p' (s (r ⟨f x, hf x x.2⟩))
    rw [hp1 _ (hf x x.2)]
    exact sub_eq_sub_iff_sub_eq_sub.2 this.symm
  rw [e1, ft_comp_comm ((h2.right f).cod R hT), e2, ft_comp_eq_trace_comp]
  congr 1
  ext y
  show r ⟨f (q (s y)), hf _ (q (s y)).2⟩ = _
  rw [hfb]
  congr 1
  show r (s y - ⟨p' (s y), hp' _⟩) = y
  rw [map_sub, hp0, hs', sub_zero]
end PadicSections.G.FiniteRankTrace₂
