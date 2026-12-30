import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
open Function SurfaceGroup

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] {t u v : P} {f : Tripod}

abbrev x : Tripod := η (c 0)

abbrev y : Tripod := η (c 1)

theorem word_induction {p : Tripod → Prop} (closed : IsClosed {w | p w}) (x : p x) (y : p y)
    (mul : ∀ v w, p v → p w → p (v * w)) (inv : ∀ w, p w → p w⁻¹) (w : Tripod) : p w := by
  let S : Subgroup Tripod := ⟨⟨⟨{w | p w}, mul _ _⟩, by simpa using mul _ _ x (inv _ x)⟩, inv _⟩
  refine denseRange_η.induction_on w closed (mem_of_generators (S.comap η) (by simp) (by simp) fun i => ?_)
  match i with
  | 0 => exact x
  | 1 => exact y
  | 2 => exact Tripod.c_two ▸ inv_mem (Subgroup.mul_mem (S.comap η) x y)

theorem word_mem {S : Subgroup P} (hS : IsClosed (S : Set P)) (hu : u ∈ S) (hv : v ∈ S) :
    ∀ w, word u v w ∈ S :=
  word_induction (hS.preimage (map_continuous (word u v))) (by simpa) (by simpa)
    (fun _ _ h h' => by simpa using mul_mem h h') (by simp)

theorem word_surjective {u v : Tripod} (r s : Tripod) (hx : word u v r = x) (hy : word u v s = y) :
    Surjective (word u v) := fun w => ⟨word r s w, by simp [hx, hy]⟩

theorem commute_word (hu : Commute t u) (hv : Commute t v) (w : Tripod) : Commute t (word u v w) :=
  mul_inv_eq_iff_eq_mul.1 (by simpa [hu.eq, hv.eq, -map_word] using map_word (inn t) u v w)

theorem commute_power (hu : Commute t u) (m) : Commute t (power u m) :=
  mul_inv_eq_iff_eq_mul.1 (by simpa [hu.eq, -map_power] using map_power (inn t) u m)

theorem commute_power_power (u : P) (m k) : Commute (power u m) (power u k) :=
  commute_power (commute_power (.refl u) m).symm k

@[simp] theorem power_one : ∀ m, power (1 : P) m = 1 := Completion.ext (by simp)

theorem power_inv (u : P) : ∀ m, power u⁻¹ m = (power u m)⁻¹ := Completion.ext (by simp)

theorem power_mul_self (u : P) : ∀ m, power (u * u) m = power u (m * m) :=
  Completion.ext (by simp [(Commute.refl u).mul_zpow])

theorem word_mul_left (hu : Commute t u) (hv : Commute t v) :
    ∀ w, word (u * t) v w = word u v w * word t 1 w := by
  have h (w w') : Commute (word u v w) (word t 1 w') :=
    commute_word (commute_word hu hv w).symm (.one_right _) w'
  exact word_induction (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) (by simp)
    (fun w w' e e' => by simp only [map_mul, e, e', (h w' w).mul_mul_mul_comm])
    fun w e => by simp only [map_inv, e, (h w w).mul_inv]

theorem mem_commutator (hx : word x 1 f = 1) (hy : word 1 y f = 1) :
    f ∈ (commutator Tripod).topologicalClosure := by
  let N := (commutator Tripod).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have := totallyDisconnected_quotient N (Subgroup.isClosed_topologicalClosure _)
  let q : Tripod →ₜ* Tripod ⧸ N := ⟨QuotientGroup.mk' N, continuous_quotient_mk'⟩
  have h : Commute (q x) (q y) := commutatorElement_eq_one_iff_commute.1 <| (QuotientGroup.eq_one_iff _).2 <|
    Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have e := word_mul_left (.one_right _) h f
  rw [one_mul, ← map_one q, ← map_word q, ← map_word q, ← map_word q, hx, hy, word_self, map_one, one_mul] at e
  exact (QuotientGroup.eq_one_iff _).1 e

theorem word_eq_one (hf : f ∈ (commutator Tripod).topologicalClosure) (h : Commute u v) : word u v f = 1 := by
  refine Subgroup.topologicalClosure_minimal _ (t := (word u v).ker) (Subgroup.commutator_le.2 fun w _ w' _ => ?_)
    (isClosed_singleton.preimage (map_continuous (word u v))) hf
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact commute_word (commute_word (.refl u) h w).symm (commute_word h.symm (.refl v) w).symm w'

theorem word_congr (hf : f ∈ (commutator Tripod).topologicalClosure) (hu : inn t u = u)
    (hv : inn t v = u * v * u⁻¹) : word t v f = word u v f := by
  have h (w) (e : t * w * t⁻¹ = u * w * u⁻¹) : Commute (u⁻¹ * t) w := by
    simpa [commute_iff_eq, mul_assoc] using congr(u⁻¹ * $e * t)
  simpa [word_eq_one hf] using word_mul_left (h u (by simpa using hu)) (h v hv) f

variable {G : Type} [Group G] [Group.FG G] {A B : Aut (Completion G)}

theorem word_apply_eq_self {z : Completion G} (hA : A z = z) (hB : B z = z) : ∀ w, word A B w z = z :=
  word_induction (isClosed_eq (by fun_prop) (by fun_prop)) (by simpa) (by simpa)
    (fun _ _ h h' => by simp [h, h']) fun w h => by simpa using congr((word A B w)⁻¹ $h).symm

theorem map_word_apply (j : Completion G →ₜ* P) (hA : ∀ z, j (A z) = u * j z * u⁻¹)
    (hB : ∀ z, j (B z) = v * j z * v⁻¹) : ∀ w z, j (word A B w z) = word u v w * j z * (word u v w)⁻¹ := by
  refine word_induction ?_ (by simpa) (by simpa) (fun _ _ h h' => by simp [h, h', mul_assoc])
    fun w h => (EquivLike.surjective (word A B w)).forall.2 (by simp [h, mul_assoc])
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (by fun_prop)

theorem exists_word_innerAut_mul (j : Completion G →ₜ* P) (hA : ∀ z, j (A z) = u * j z * u⁻¹)
    (hB : ∀ z, j (B z) = v * j z * v⁻¹) (e : Completion G) :
    ∀ w, ∃ z, word A (inn e * B) w = inn z * word A B w ∧ word u (j e * v) w = j z * word u v w := by
  have hj := map_word_apply j hA hB
  refine word_induction ?_ ⟨1, by simp⟩ ⟨e, by simp⟩ ?_ ?_
  · have : IsClosed {p : Tripod × Completion G | word A (inn e * B) p.1 = inn p.2 * word A B p.1 ∧
        word u (j e * v) p.1 = j p.2 * word u v p.1} :=
      .inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) (by fun_prop))
    simpa [Set.image] using isClosedMap_fst_of_compactSpace _ this
  · rintro w w' ⟨z, h₁, h₂⟩ ⟨z', h₃, h₄⟩
    exact ⟨z * word A B w z', by simp [h₁, h₃, ← conj_innerAut, mul_assoc], by simp [h₂, h₄, hj, mul_assoc]⟩
  · rintro w ⟨z, h₁, h₂⟩
    exact ⟨word A B w⁻¹ z⁻¹, by simp [h₁, ← conj_innerAut, mul_assoc], by rw [hj]; simp [h₂, mul_assoc]⟩

theorem power_apply {e z : Completion G} (he : A e = e) (hz : A z = e * z * e⁻¹) :
    ∀ m, power A m z = power e m * z * (power e m)⁻¹ := by
  have hc : Commute (inn e) A := (mul_inv_eq_iff_eq_mul.1 (by rw [conj_innerAut, he])).symm
  refine Completion.ext fun k => ?_
  have h : ((inn e)⁻¹ * A) z = z := by simp [hz, mul_assoc]
  have := word_apply_eq_self h h (x ^ k.toAdd)
  rw [map_zpow, word_x, hc.inv_left.mul_zpow, inv_zpow, ← map_zpow, Aut.mul_apply, innerAut_inv_apply] at this
  simpa [mul_assoc] using congr(e ^ k.toAdd * $this * (e ^ k.toAdd)⁻¹)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
