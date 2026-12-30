import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
namespace PadicSections.G.LocalCurveModels

section D
variable {K : Type} [CommRing K] (A : Subring K)

theorem LtL_O5_Sq_two (a b : K) :
    Submodule.span A {a} * Submodule.span A {1, b} = Submodule.span A {a, a * b} := by
  rw [Submodule.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl, y, hy, rfl⟩
    rcases hy with rfl | rfl
    · left; ring
    · right; rfl
  · rintro (h | h)
    · exact ⟨a, rfl, 1, Or.inl rfl, by rw [h, mul_one]⟩
    · exact ⟨a, rfl, b, Or.inr rfl, h.symm⟩

theorem LtL_O5_Sq_four (g h : K) :
    Submodule.span A {1, g} * Submodule.span A {1, h} = Submodule.span A {1, g, h, g * h} := by
  rw [Submodule.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; ring
    · right; right; left; ring
    · right; left; ring
    · right; right; right; rfl
  · rintro (e | e | e | e)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by rw [e, mul_one]⟩
    · exact ⟨g, Or.inr rfl, 1, Or.inl rfl, by rw [e, mul_one]⟩
    · exact ⟨1, Or.inl rfl, h, Or.inr rfl, by rw [e, one_mul]⟩
    · exact ⟨g, Or.inr rfl, h, Or.inr rfl, e.symm⟩

theorem LtL_O5_Sq_one (a b : K) : Submodule.span A {a} * Submodule.span A {b} = Submodule.span A {a * b} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem LtL_O5_Sq_pair (X Y x y la I v : K) (hXA : X ∈ A) (hYA : Y ∈ A) (hxA : x ∈ A) (hyA : y ∈ A) (hlaA : la ∈ A)
    (hvA : v ∈ A) (H1 : Y ^ 2 = X * (X - 1) * (X - la)) (H2 : y ^ 2 = x * (x - 1) * (x - la))
    (hI : (X - x) * I = 1) (hv : (2 * y) * v = 1) :
    Submodule.span A {1, (Y + y) * I} * Submodule.span A {1, (Y - y) * I} = Submodule.span A {I} := by
  have hsm : ∀ {c z : K}, c ∈ A → z ∈ Submodule.span A {I} → c * z ∈ Submodule.span A {I} :=
    fun hc hz => Submodule.smul_mem _ (⟨_, hc⟩ : A) hz
  have hI' : I ∈ Submodule.span A {I} := Submodule.subset_span rfl
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro z ⟨p, hp, q, hq, rfl⟩
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [mul_one, ← hI]; exact hsm (Subring.sub_mem _ hXA hxA) hI'
    · rw [one_mul]; exact hsm (Subring.sub_mem _ hYA hyA) hI'
    · rw [mul_one]; exact hsm (Subring.add_mem _ hYA hyA) hI'
    · have e : (Y + y) * I * ((Y - y) * I) = (X ^ 2 + X * x + x ^ 2 - (1 + la) * (X + x) + la) * I := by
        linear_combination I ^ 2 * (H1 - H2) + (X ^ 2 + X * x + x ^ 2 - (1 + la) * (X + x) + la) * I * hI
      rw [e]
      refine hsm ?_ hI'
      have h1 : (1 : K) ∈ A := Subring.one_mem _
      exact Subring.add_mem _ (Subring.sub_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _ hXA 2)
        (Subring.mul_mem _ hXA hxA)) (Subring.pow_mem _ hxA 2)) (Subring.mul_mem _ (Subring.add_mem _ h1 hlaA)
        (Subring.add_mem _ hXA hxA))) hlaA
  · rw [Submodule.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    have hg : (Y + y) * I ∈ Submodule.span A {1, (Y + y) * I} * Submodule.span A {1, (Y - y) * I} := by
      have := Submodule.mul_mem_mul (Submodule.subset_span (by simp) : (Y + y) * I ∈ Submodule.span A {1, (Y + y) * I})
        (Submodule.subset_span (by simp) : (1 : K) ∈ Submodule.span A {1, (Y - y) * I})
      rwa [mul_one] at this
    have hg' : (Y - y) * I ∈ Submodule.span A {1, (Y + y) * I} * Submodule.span A {1, (Y - y) * I} := by
      have := Submodule.mul_mem_mul (Submodule.subset_span (by simp) : (1 : K) ∈ Submodule.span A {1, (Y + y) * I})
        (Submodule.subset_span (by simp) : (Y - y) * I ∈ Submodule.span A {1, (Y - y) * I})
      rwa [one_mul] at this
    have e : I = v * ((Y + y) * I - (Y - y) * I) := by linear_combination (-I) * hv
    have hmem := Submodule.smul_mem _ (⟨v, hvA⟩ : A) (Submodule.sub_mem _ hg hg')
    rw [SetLike.mem_coe]
    convert hmem using 1

theorem LtL_O5_Sq_a (α α' g0 g0' g1 g2 g1' g2' I0 I1 I2 : K)
    (hp : Submodule.span A {α, α * g0} = Submodule.span A {1, g1, g2, g1 * g2})
    (hn : Submodule.span A {α', α' * g0'} = Submodule.span A {1, g1', g2', g1' * g2'})
    (h0 : Submodule.span A {1, g0} * Submodule.span A {1, g0'} = Submodule.span A {I0})
    (h1 : Submodule.span A {1, g1} * Submodule.span A {1, g1'} = Submodule.span A {I1})
    (h2 : Submodule.span A {1, g2} * Submodule.span A {1, g2'} = Submodule.span A {I2}) :
    ∃ c ∈ A, α * α' * I0 = c * (I1 * I2) := by
  have key : Submodule.span A {α * α' * I0} = Submodule.span A {I1 * I2} := by
    rw [← LtL_O5_Sq_one, ← LtL_O5_Sq_one, ← h0, ← LtL_O5_Sq_one, ← h1, ← h2]
    have ep := LtL_O5_Sq_two A α g0
    have en := LtL_O5_Sq_two A α' g0'
    rw [hp, ← LtL_O5_Sq_four] at ep
    rw [hn, ← LtL_O5_Sq_four] at en
    calc Submodule.span A {α} * Submodule.span A {α'} * (Submodule.span A {1, g0} * Submodule.span A {1, g0'})
        = (Submodule.span A {α} * Submodule.span A {1, g0}) * (Submodule.span A {α'} * Submodule.span A {1, g0'}) := by
          ac_rfl
      _ = (Submodule.span A {1, g1} * Submodule.span A {1, g2}) * (Submodule.span A {1, g1'} * Submodule.span A {1, g2'}) := by
          rw [ep, en]
      _ = Submodule.span A {1, g1} * Submodule.span A {1, g1'} * (Submodule.span A {1, g2} * Submodule.span A {1, g2'}) := by
          ac_rfl
  have hm : α * α' * I0 ∈ Submodule.span A {I1 * I2} := by rw [← key]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  exact ⟨c.1, c.2, hc.symm⟩
end D

end PadicSections.G.LocalCurveModels
