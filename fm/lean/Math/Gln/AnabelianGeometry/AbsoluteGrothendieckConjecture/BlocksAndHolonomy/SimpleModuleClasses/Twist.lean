import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k}

theorem connection_add_smul_one {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (c : k) (v : Fin t → k) :
    nb E (B + c • (1 : Matrix (Fin t) (Fin t) k)) v = nb E B v + c • v := by
  funext i
  simp [nb, Matrix.add_mulVec, Matrix.smul_mulVec, add_assoc]

@[reducible] def simpleModuleTwist (c : k) (S : Sm E) : Sm E where
  t := S.t
  B := S.B + c • 1
  pos := S.pos
  simple := fun A hA => S.simple A fun v hv => by
    have h := hA v hv
    rw [connection_add_smul_one] at h
    simpa using A.sub_mem h (A.smul_mem c hv)

def omV (τ : k ≃+* k) (t : ℕ) : (Fin t → k) ≃+ (Fin t → k) := AddEquiv.piCongrRight fun _ => τ.toAddEquiv

theorem omV_apply (τ : k ≃+* k) {t : ℕ} (v : Fin t → k) (i : Fin t) : omV τ t v i = τ (v i) := rfl
theorem omV_symm_apply (τ : k ≃+* k) {t : ℕ} (v : Fin t → k) (i : Fin t) : (omV τ t).symm v i = τ.symm (v i) := rfl

theorem omV_smul (τ : k ≃+* k) {t : ℕ} (a : k) (v : Fin t → k) : omV τ t (a • v) = τ a • omV τ t v := by
  funext i; simp [omV_apply]
theorem omV_symm_smul (τ : k ≃+* k) {t : ℕ} (a : k) (v : Fin t → k) :
    (omV τ t).symm (a • v) = τ.symm a • (omV τ t).symm v := by
  funext i; simp [omV_symm_apply]

theorem connection_map_omV {τ : k ≃+* k} (h : Comm E τ) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (v : Fin t → k) :
    nb E (B.map τ) (omV τ t v) = omV τ t (nb E B v) := by
  funext i
  simp [nb, omV_apply, Matrix.mulVec, dotProduct, h (v i), map_sum]

@[reducible] def simpleModuleConjugate (τ : k ≃+* k) (h : Comm E τ) (S : Sm E) : Sm E where
  t := S.t
  B := S.B.map τ
  pos := S.pos
  simple := fun A hA => by
    let A' : Submodule k (Fin S.t → k) :=
      { carrier := {v | omV τ S.t v ∈ A}
        add_mem' := fun {a b} ha hb => by
          change omV τ S.t (a + b) ∈ A
          rw [map_add]; exact A.add_mem ha hb
        zero_mem' := by
          change omV τ S.t 0 ∈ A
          rw [map_zero]; exact A.zero_mem
        smul_mem' := fun c v hv => by
          change omV τ S.t (c • v) ∈ A
          rw [omV_smul]; exact A.smul_mem _ hv }
    have hm : ∀ v, v ∈ A' ↔ omV τ S.t v ∈ A := fun v => Iff.rfl
    rcases S.simple A' (fun v hv => by rw [hm, ← connection_map_omV h]; exact hA _ hv) with h0 | h0
    · left
      rw [eq_bot_iff]
      intro v hv
      have : (omV τ S.t).symm v ∈ A' := by rw [hm]; simpa using hv
      rw [h0, Submodule.mem_bot] at this
      simpa using this
    · right
      rw [eq_top_iff]
      intro v _
      have : (omV τ S.t).symm v ∈ A' := by rw [h0]; trivial
      rw [hm] at this
      simpa using this

def linearizeSemilinear {τ : k ≃+* k} {t t' : ℕ} (P : (Fin t → k) ≃+ (Fin t' → k)) (hP : ∀ (a : k) v, P (a • v) = τ a • P v) :
    (Fin t → k) ≃ₗ[k] (Fin t' → k) :=
  { (omV τ t).symm.trans P with
    map_smul' := fun a v => by
      change P ((omV τ t).symm (a • v)) = a • P ((omV τ t).symm v)
      rw [omV_symm_smul, hP]; simp }

theorem linearizeSemilinear_apply {τ : k ≃+* k} {t t' : ℕ} (P : (Fin t → k) ≃+ (Fin t' → k))
    (hP : ∀ (a : k) v, P (a • v) = τ a • P v) (v : Fin t → k) : linearizeSemilinear P hP (omV τ t v) = P v := by
  change P ((omV τ t).symm (omV τ t v)) = _
  simp

theorem rel_simpleModuleTwist (c : k) {S S' : Sm E} (h : S.Rel S') : (simpleModuleTwist c S).Rel (simpleModuleTwist c S') := by
  obtain ⟨j, P, hP⟩ := h
  refine ⟨j, P, fun v => ?_⟩
  change P (nb E (S.B + c • 1) v) = nb E (S'.B + c • 1) (P v) + (j : k) • P v
  rw [connection_add_smul_one, connection_add_smul_one, map_add, hP, map_smul]
  abel

theorem rel_ac {τ : k ≃+* k} (hτ : Comm E τ) {S S' : Sm E} (h : S.Rel S') :
    (simpleModuleConjugate τ hτ S).Rel (simpleModuleConjugate τ hτ S') := by
  obtain ⟨j, P, hP⟩ := h
  have hs : ∀ (a : k) v, (P.toAddEquiv.trans (omV τ S'.t)) (a • v) = τ a • (P.toAddEquiv.trans (omV τ S'.t)) v := by
    intro a v
    change omV τ S'.t (P (a • v)) = τ a • omV τ S'.t (P v)
    rw [map_smul, omV_smul]
  refine ⟨j, linearizeSemilinear (P.toAddEquiv.trans (omV τ S'.t)) hs, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := (omV τ S.t).surjective v
  change linearizeSemilinear _ hs (nb E (S.B.map τ) _) = nb E (S'.B.map τ) (linearizeSemilinear _ hs _) + (j : k) • linearizeSemilinear _ hs _
  rw [connection_map_omV hτ, linearizeSemilinear_apply, linearizeSemilinear_apply]
  change omV τ S'.t (P _) = nb E (S'.B.map τ) (omV τ S'.t (P v)) + (j : k) • omV τ S'.t (P v)
  rw [hP, map_add, connection_map_omV hτ, omV_smul, map_intCast]

def classTwist (c : k) : SimpleObjectsUpToShift E → SimpleObjectsUpToShift E := Quot.map (simpleModuleTwist c) fun _ _ h => rel_simpleModuleTwist c h
open Classical in
def classConjugate (τ : k ≃+* k) : SimpleObjectsUpToShift E → SimpleObjectsUpToShift E :=
  if h : Comm E τ then Quot.map (simpleModuleConjugate τ h) fun _ _ h' => rel_ac h h' else id

theorem classConjugate_isUnionOfBlocks {τ : k ≃+* k} (h : Comm E τ) (S : Sm E) : classConjugate τ S.cl = (simpleModuleConjugate τ h S).cl := by
  have : classConjugate (E := E) τ = Quot.map (simpleModuleConjugate τ h) fun _ _ h' => rel_ac h h' := dif_pos h
  rw [this]
  rfl

theorem class_eq_classTwist (S S' : Sm E) (c : k) (P : (Fin S.t → k) ≃ₗ[k] (Fin S'.t → k))
    (h : ∀ v, nb E S'.B (P v) = P (nb E S.B v + c • v)) : S'.cl = classTwist c S.cl := by
  refine (Quot.sound ⟨0, P, fun v => ?_⟩ : (simpleModuleTwist c S).cl = S'.cl).symm
  change P (nb E (S.B + c • 1) v) = _
  rw [connection_add_smul_one, h]; simp

theorem cl_eq_classConjugate_of_semilinear (S S' : Sm E) (τ : k ≃+* k) (P : (Fin S.t → k) ≃+ (Fin S'.t → k)) (hτ : Comm E τ)
    (hP : ∀ (a : k) v, P (a • v) = τ a • P v) (h : ∀ v, nb E S'.B (P v) = P (nb E S.B v)) :
    S'.cl = classConjugate τ S.cl := by
  rw [classConjugate_isUnionOfBlocks hτ]
  refine (Quot.sound ⟨0, linearizeSemilinear P hP, fun v => ?_⟩ : (simpleModuleConjugate τ hτ S).cl = S'.cl).symm
  obtain ⟨v, rfl⟩ := (omV τ S.t).surjective v
  change linearizeSemilinear _ hP (nb E (S.B.map τ) _) = nb E S'.B (linearizeSemilinear _ hP _) + _
  rw [connection_map_omV hτ, linearizeSemilinear_apply, linearizeSemilinear_apply, h]; simp

theorem acts_classTwist_classConjugate : Acts E classTwist classConjugate where
  twist_spec₂ := class_eq_classTwist
  ac_spec := cl_eq_classConjugate_of_semilinear
  additiveActionZero := by
    rintro ⟨S⟩
    exact (class_eq_classTwist S S 0 (LinearEquiv.refl _ _) (by simp)).symm
  additiveActionAdd := by
    rintro a a' ⟨S⟩
    refine (class_eq_classTwist S (simpleModuleTwist a (simpleModuleTwist a' S)) (a + a') (LinearEquiv.refl _ _) fun v => ?_).symm
    change nb E (S.B + a' • 1 + a • 1) v = nb E S.B v + (a + a') • v
    rw [connection_add_smul_one, connection_add_smul_one, add_smul]; abel
  ac_one := by
    rintro ⟨S⟩
    exact (cl_eq_classConjugate_of_semilinear S S _ (AddEquiv.refl _) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)).symm
  ac_mul := by
    rintro τ τ' ⟨S⟩ h h'
    have h2 : Comm E (τ'.trans τ) := fun a => by simp [h' a, h (τ' a)]
    change classConjugate _ S.cl = classConjugate τ (classConjugate τ' S.cl)
    rw [classConjugate_isUnionOfBlocks h', classConjugate_isUnionOfBlocks h]
    refine (cl_eq_classConjugate_of_semilinear S (simpleModuleConjugate τ h (simpleModuleConjugate τ' h' S)) _ ((omV τ' S.t).trans (omV τ S.t)) h2 (fun a v => ?_) fun v => ?_).symm
    · funext i; simp [omV_apply]
    · change nb E ((S.B.map τ').map τ) (omV τ S.t (omV τ' S.t v)) = omV τ S.t (omV τ' S.t _)
      rw [connection_map_omV h, connection_map_omV h']
  action_twist := by
    rintro τ a ⟨S⟩ h
    change classConjugate τ (simpleModuleTwist a S).cl = classTwist (τ a) (classConjugate τ S.cl)
    rw [classConjugate_isUnionOfBlocks h, classConjugate_isUnionOfBlocks h]
    refine class_eq_classTwist (simpleModuleConjugate τ h S) (simpleModuleConjugate τ h (simpleModuleTwist a S)) (τ a) (LinearEquiv.refl _ _) fun v => ?_
    obtain ⟨v, rfl⟩ := (omV τ S.t).surjective v
    change nb E ((S.B + a • 1).map τ) (omV τ S.t v) = nb E (S.B.map τ) (omV τ S.t v) + τ a • omV τ S.t v
    rw [connection_map_omV h, connection_map_omV h, connection_add_smul_one, map_add, omV_smul]

theorem simpleModule_rel_equivalence : Equivalence (Sm.Rel (E := E)) where
  refl := fun S => ⟨0, LinearEquiv.refl _ _, fun v => by simp⟩
  symm := by
    rintro S S' ⟨j, P, h⟩
    refine ⟨-j, P.symm, fun v => ?_⟩
    obtain ⟨v, rfl⟩ := P.surjective v
    apply P.injective
    rw [map_add, map_smul, P.symm_apply_apply, P.apply_symm_apply, h]
    simp
  trans := by
    rintro S S' S'' ⟨j, P, h⟩ ⟨j', P', h'⟩
    refine ⟨j + j', P.trans P', fun v => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [h, map_add, h', map_smul, Int.cast_add, add_smul]; abel

theorem rel_of_cl_eq {S S' : Sm E} (h : S.cl = S'.cl) : S.Rel S' :=
  simpleModule_rel_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h)

end
end AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
