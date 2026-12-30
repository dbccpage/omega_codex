import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.QuaternionForms.ValuedField.Field

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms

variable {E E' E'' : Type} [OpField E] [OpField E'] [OpField E''] {a b c e : E} {X Y : (lin E).Sub Unit} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

def ran (a : E) : (lin E).Sub Unit := Converse.line fun _ => a

def linEmb (φ : E →ₒ E') : SitedFieldEmbedding (lin E) (lin E') := OpHom.toSitedFieldEmbedding ((toOp E').comp (φ.comp (ofOp E)))

def imageBy {K : Lin} [Tensor K] (j : SitedFieldEmbedding (lin E) K) (c : E) (B : K.Sub Unit) : K.Sub Unit := (j (toOp E c).graph).relImage B

theorem mem_ran {x : Unit → E} : x ∈ ran a ↔ a ∣ x () := by simp [ran, Converse.mem_line, Unique.forall_iff, Dvd.dvd, eq_comm]

theorem ran_le : ran a ≤ X ↔ (fun _ => a) ∈ X := Converse.line_le

theorem ran_le_ran : ran a ≤ ran b ↔ b ∣ a := ran_le.trans mem_ran

@[simp] theorem rk_ran (a : E) : rk (ran a) = ‖a‖ := Converse.rk_line _

@[simp] theorem perm_ran (g : 𝔖) (a : E) : perm g (ran a) = ran (g • a) := Converse.smul_line

@[simp] theorem smul_ran (g : 𝔖) (a : E) : g • ran a = ran (g • a) := Converse.smul_line

theorem ran_surjective : Function.Surjective (ran (E := E)) := fun X => (Converse.exists_line X).imp fun _ h => h.1

@[simp] theorem ran_zero : ran (0 : E) = ⊥ := rk_eq_zero.1 (by simp)

theorem ran_eq_top : ran a = ⊤ ↔ IsUnit a :=
  ⟨fun h => isUnit_iff_rank.2 (by simp [← rk_ran, h]), fun h => top_unique fun _ _ => mem_ran.2 h.dvd⟩

@[simp] theorem ran_one : ran (1 : E) = ⊤ := ran_eq_top.2 isUnit_one

theorem ran_mul_le (a b : E) : ran (a * b) ≤ ran a := ran_le_ran.2 (dvd_mul_right ..)

theorem ran_add_le (h : ran a ≤ X) (k : ran b ≤ X) : ran (a + b) ≤ X := ran_le.2 (add_mem (s := X) (ran_le.1 h) (ran_le.1 k))

theorem ran_sub_le (h : ran a ≤ X) (k : ran b ≤ X) : ran (a - b) ≤ X := ran_le.2 (sub_mem (H := X) (ran_le.1 h) (ran_le.1 k))

theorem ran_mul_unit (a : E) (h : IsUnit b) : ran (a * b) = ran a := by
  obtain ⟨b, rfl⟩ := h
  exact (ran_mul_le ..).antisymm (by simpa using ran_mul_le (a * b) ↑b⁻¹)

theorem ran_le_idem (i : e * e = e) : ran a ≤ ran e ↔ e * a = a :=
  ran_le_ran.trans ⟨fun ⟨c, h⟩ => by rw [h, ← mul_assoc, i], fun h => ⟨a, h.symm⟩⟩

theorem ran_le_sup : ran c ≤ ran a ⊔ ran b ↔ ∃ x y, c = a * x + b * y := by
  refine ⟨fun h => ?_, fun ⟨x, y, h⟩ => h ▸ ran_add_le (le_sup_of_le_left (ran_mul_le ..)) (le_sup_of_le_right (ran_mul_le ..))⟩
  obtain ⟨p, m, q, n, h⟩ := Lin.Sub.mem_sup.1 (ran_le.1 h)
  obtain ⟨x, m⟩ := mem_ran.1 m
  obtain ⟨y, n⟩ := mem_ran.1 n
  exact ⟨x, y, by rw [← m, ← n]; exact (congrFun h ()).symm⟩

theorem on_iff_lies {ι : Type} [Finite ι] {S} {X : (lin E).Sub ι} : On S X ↔ Lies S X := Iff.rfl

theorem on_ran {S} (h : Lies S a) : On S (ran a) := on_iff_lies.2 (h.of (by simp +contextual))

theorem ran_apart (h : a ⫫ z) : ran a ⫫ z := h.of (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply ran_apart)

theorem ran_mul (h : a ⫫ b) : ran (a * b) = ran a ⊓ ran b :=
  eq_of_le_of_rk_le (le_inf (ran_mul_le ..) (h.commute.eq ▸ ran_mul_le ..)) (by rw [Converse.rk_inf (by apart)]; simp [h.rank_mul, mul_comm])

theorem range_toOp (a : E) : (toOp E a).range = ran a := by
  ext x
  rw [mem_ran, Op.mem_range]
  exact exists_congr fun _ => eq_comm

@[simp] theorem linEmb_ran (φ : E →ₒ E') (a : E) : linEmb φ (ran a) = ran (φ a) := by
  rw [← range_toOp, ← range_toOp, linEmb, OpHom.toFEmb_range]; simp

@[simp] theorem linEmb_graph (φ : E →ₒ E') (a : E) : linEmb φ (toOp E a).graph = (toOp E' (φ a)).graph := by
  rw [linEmb, OpHom.toFEmb_graph]; simp

theorem lin_ext {L : Lin} [Tensor L] [Complete L] [Products L] {σ τ : SitedFieldEmbedding (lin E) L} (h : ∀ a, σ (toOp E a).graph = τ (toOp E a).graph) : σ = τ :=
  fEmb_ext (toOp_surjective.forall.2 h)

@[simp] theorem linEmb_id : linEmb (.id E) = .id _ := lin_ext (by simp)

theorem linEmb_comp (ψ : E' →ₒ E'') (φ : E →ₒ E') : linEmb (ψ.comp φ) = (linEmb ψ).comp (linEmb φ) := lin_ext (by simp)

scoped macro (priority := high) "apart" : tactic => `(tactic| focus (
  (repeat' first | apart_close | apart_step) <;> (apply Apart.symm; repeat' first | apart_close | apart_step) <;> fail "apart failed"))

end Grand
