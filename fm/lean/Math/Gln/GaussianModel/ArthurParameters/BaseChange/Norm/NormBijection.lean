import Gln.GaussianModel.ArthurParameters.BaseChange.Matching
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.CyclicNorm
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Commute.Hom

namespace ArthurParameters.Change.Norms
variable {A A' X : Type} [Group A] [Group A'] [MulAction A' X]

structure Toral (θ : A' → A') (l : ℕ) (γ : A') (y : X) (P : A' → Prop) : Prop where
  comm {a b} : Commute a γ → Commute b γ → Commute a b
  rational {a b} : Commute a γ → Commute b γ → a • y = y → b • y = y → twistedNorm θ a l = twistedNorm θ b l → ∃ s, Commute s γ ∧ s • y = y ∧ s * a * (θ s)⁻¹ = b
  adelic {a b} : Commute a γ → Commute b γ → twistedNorm θ a l = twistedNorm θ b l → ∃ s, Commute s γ ∧ P s ∧ s * a * (θ s)⁻¹ = b
  hasse {a} : Commute a γ → twistedNorm θ a l = γ → ∃ s, s • y = y ∧ twistedNorm θ s l = γ

theorem exists_matching {j : A →* A'} {θ : A' →* A'} {τ : X → X} {L' : Subgroup A'} {D : Set A} {D' : Set A'} {l : ℕ} (inj : Function.Injective j)
    (fix : ∀ g, θ g = g ↔ ∃ h, j h = g) (order : ∀ g, θ^[l] g = g) (order' : ∀ y, τ^[l] y = y) (smul : ∀ g y, τ (g • y) = θ g • τ y)
    (P : A' → X → A' → Prop) (Q : A → A' → Prop) (toral : ∀ h ∈ D, ∀ y, j h • y = y → Toral θ l (j h) y (P (j h) y))
    (root : ∀ h ∈ D, ∀ y : X, j h • y = y → ∃ δ, twistedNorm θ δ l = j h ∧ Q h δ ∧ ∀ g', g' * δ * (θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (j g)⁻¹ ∈ L' ∧ g * h * g⁻¹ ∈ D)
    (norm : ∀ x ∈ D', ∀ y : X, twistedNorm θ x l • y = y → ∃ g, ∃ h ∈ D, g * twistedNorm θ x l * g⁻¹ = j h) :
    ∃ M : Matching j θ τ L' D D', ∀ k, Q (M.h k) (M.δ k) ∧ ∃ t, t • M.ω k = M.ω' k ∧ P (j (M.h k)) (M.ω k) t := by
  have θj (h) : θ (j h) = j h := (fix _).2 ⟨h, rfl⟩
  have conj (g x) : twistedNorm θ (g * x * (θ g)⁻¹) l = g * twistedNorm θ x l * g⁻¹ := by rw [twistedNorm_conj, order]
  have comm {δ h} (e : twistedNorm θ δ l = j h) : Commute δ (j h) := by have := twistedNorm_semiconj θ (order δ); rwa [e, θj] at this
  have move {a t : A'} {y : X} (c : Commute t a) : a • t • y = t • y ↔ a • y = y := by rw [smul_smul, ← c.eq, mul_smul, smul_eq_iff_eq_inv_smul, inv_smul_smul]
  obtain ⟨I, h, ω, mem, fixed, loop, cover, distinct⟩ : ∃ (I : Type) (h : I → A) (ω : I → X), (∀ c, h c ∈ D) ∧ (∀ c, τ (ω c) = ω c) ∧ (∀ c, j (h c) • ω c = ω c) ∧
      (∀ x y, τ y = y → j x • y = y → x ∈ D → ∃ c g, g * h c * g⁻¹ = x ∧ j g • ω c = y) ∧ ∀ c d g, g * h c * g⁻¹ = h d → j g • ω c = ω d → c = d := by
    let s : Setoid {p : A × X // p.1 ∈ D ∧ τ p.2 = p.2 ∧ j p.1 • p.2 = p.2} := ⟨fun p q => ∃ g, g * p.1.1 * g⁻¹ = q.1.1 ∧ j g • p.1.2 = q.1.2,
      fun _ => ⟨1, by simp⟩, fun ⟨g, a, b⟩ => ⟨g⁻¹, by simp [← a, ← b, mul_assoc]⟩,
      fun ⟨g, a, b⟩ ⟨k, c, d⟩ => ⟨k * g, by simp [← c, ← d, ← a, ← b, mul_assoc, mul_smul]⟩⟩
    exact ⟨Quotient s, (·.out.1.1), (·.out.1.2), (·.out.2.1), (·.out.2.2.1), (·.out.2.2.2),
      fun x y a b m => ⟨_, Quotient.mk_out (s := s) ⟨(x, y), m, a, b⟩⟩, fun c d g a b => Quotient.out_equiv_out.1 ⟨g, a, b⟩⟩
  have T c := toral _ (mem c) _ (loop c)
  choose δ nδ real support using fun c => root _ (mem c) _ (loop c)
  choose ε fε nε using fun c => (T c).hasse (comm (nδ c)) (nδ c)
  choose t ct bounded et using fun c => (T c).adelic (comm (nε c)) (comm (nδ c)) ((nε c).trans (nδ c).symm)
  refine ⟨⟨I, h, δ, ω, fun c => t c • ω c, fixed, loop, fun c => by simp [← et, smul, mul_smul, fixed, fε], cover, fun x y e m => ?_, distinct,
    fun c d g a b => ?_, fun c g' => ⟨fun ⟨a, b⟩ => ?_, ?_⟩, support⟩, fun c => ⟨real c, _, rfl, bounded c⟩⟩
  · have it (k) : twistedNorm θ x k • τ^[k] y = y := by
      induction k with
      | zero => simp [twistedNorm]
      | succ k ih => rw [twistedNorm, Function.iterate_succ_apply', mul_smul, ← smul, ih, e]
    have ly : twistedNorm θ x l • y = y := by simpa only [order'] using it l
    obtain ⟨g, k, m, nx⟩ := norm x m y ly
    have lk : j k • g • y = g • y := by simp [← nx, mul_smul, ly]
    have T := toral k m _ lk
    rw [← conj] at nx
    obtain ⟨s, fs, ns⟩ := T.hasse (comm nx) nx
    obtain ⟨u, cu, -, eu⟩ := T.adelic (comm nx) (comm ns) (nx.trans ns.symm)
    rw [← move (T.comm cu (comm ns))] at fs
    rw [← move cu] at lk
    have : s • τ (u • g • y) = u • g • y := by simp [← eu, mul_smul, smul, e]
    obtain ⟨c, a, ea, fa⟩ := cover k _ ((eq_inv_smul_iff.2 this).trans (inv_smul_eq_iff.2 fs.symm)) lk m
    have na : twistedNorm θ (j a * ε c * (θ (j a))⁻¹) l = j k := by rw [conj, nε, ← ea]; simp
    obtain ⟨b, -, fb, eb⟩ := (toral k m _ lk).rational (comm na) (comm ns) (by simp [← fa, θj, mul_smul, fε]) fs (na.trans ns.symm)
    refine ⟨c, g⁻¹ * u⁻¹ * b * j a * (t c)⁻¹, ?_, by simp [mul_smul, fa, fb]⟩
    simpa [← et, ← eu, mul_assoc] using congr(g⁻¹ * u⁻¹ * $eb * θ u * θ g)
  · obtain ⟨k, ek, fk⟩ : ∃ k, SemiconjBy k (j (h c)) (j (h d)) ∧ k • ω c = ω d :=
      ⟨(t d)⁻¹ * g * t c, .mul_left (.mul_left (ct d).inv_left (by rw [← nδ d, ← a, conj, nδ]; exact .conj_mk ..)) (ct c), by simp [mul_smul, b]⟩
    have ek' : SemiconjBy (θ k) (j (h c)) (j (h d)) := by simpa only [θj] using ek.map θ
    obtain ⟨s, cs, fs, es⟩ := (T c).rational (.one_left _) (ek.inv_symm_left.mul_left ek') (one_smul ..)
      (by rw [mul_smul, inv_smul_eq_iff, fk, ← fixed c, ← smul, fk, fixed]) (by simpa using (conj k⁻¹ 1).symm)
    obtain ⟨r, er⟩ := (fix (k * s)).1 (by simpa [mul_assoc] using congr(k * $es * θ s).symm)
    exact distinct c d r (mul_inv_eq_of_eq_mul (inj (by simpa only [map_mul, er] using (ek.mul_left cs).eq))) (by rw [er, mul_smul, fs, fk])
  · have cg : Commute g' (j (h c)) := mul_inv_eq_iff_eq_mul.1 (by rw [← nδ, ← conj, a])
    obtain ⟨g, rfl⟩ := (fix g').1 (by rwa [((T c).comm cg (comm (nδ c))).eq, mul_inv_eq_iff_eq_mul, mul_right_inj, eq_comm] at a)
    exact ⟨g, rfl, (cg.of_map inj).mul_inv_cancel, (move ((T c).comm (ct c) cg)).1 b⟩
  · rintro ⟨g, rfl, a, b⟩
    have cg := Commute.map (mul_inv_eq_iff_eq_mul.1 a) j
    exact ⟨by rw [θj, ((T c).comm cg (comm (nδ c))).mul_inv_cancel], (move ((T c).comm (ct c) cg)).2 b⟩

end ArthurParameters.Change.Norms
