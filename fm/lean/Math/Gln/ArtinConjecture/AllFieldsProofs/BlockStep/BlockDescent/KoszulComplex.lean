import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.ConeAndShift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {r : ℕ}

section Kos
variable (E : Cx A) (g : ℤ) (t : Fin r → A)

abbrev KX (r : ℕ) (E : Cx A) (g n : ℤ) : Type := ∀ J : Finset (Fin r), ∀ m : {m : ℤ // m = n + 1 + g + J.card}, E.X m

def kc (J : Finset (Fin r)) (a : Fin r) : A := -((-1) ^ {b ∈ J | b < a}.card * t a)
def koszulSign₃ (J : Finset (Fin r)) : ℤˣ := -(g + J.card).negOnePow

theorem card_insert_intCast_of_notMem {J : Finset (Fin r)} {a : Fin r} (ha : a ∉ J) : ((insert a J).card : ℤ) = J.card + 1 := by
  rw [Finset.card_insert_of_notMem ha]; push_cast; ring

theorem koszulSign_insert {J : Finset (Fin r)} {a : Fin r} (ha : a ∉ J) : koszulSign₃ g (insert a J) = -koszulSign₃ g J := by
  simp only [koszulSign₃, card_insert_intCast_of_notMem ha, ← add_assoc, Int.negOnePow_succ, neg_neg]

variable {E g} in
theorem koszulTerm_congr {n : ℤ} (v : KX r E g n) {J J' : Finset (Fin r)} (hJ : J = J') (m : ℤ) (p : m = n + 1 + g + J.card)
    (p' : m = n + 1 + g + J'.card) : v J ⟨m, p⟩ = v J' ⟨m, p'⟩ := by subst hJ; rfl

variable {E g} in
theorem d_koszulTerm_congr {n : ℤ} (v : KX r E g n) (J : Finset (Fin r)) {k k' : ℤ} (hk : k = n + 1 + g + J.card) (hk' : k' = n + 1 + g + J.card)
    (m : ℤ) : (E.d k m).hom (v J ⟨k, hk⟩) = (E.d k' m).hom (v J ⟨k', hk'⟩) := by
  obtain rfl : k = k' := hk.trans hk'.symm; rfl

theorem degree_insert_eq {n n' m : ℤ} (h : n' = n + 1) {J : Finset (Fin r)} {a : Fin r} (ha : a ∉ J) (hm : m = n' + 1 + g + J.card) :
    m = n + 1 + g + (insert a J).card := by rw [hm, card_insert_intCast_of_notMem ha, h]; ring

def koszulInsertComponent {n : ℤ} (v : KX r E g n) (J : Finset (Fin r)) (a : Fin r) (m : ℤ) (hm : m = n + 1 + 1 + g + J.card) : E.X m :=
  if ha : a ∈ J then 0 else v (insert a J) ⟨m, degree_insert_eq g rfl ha hm⟩

def koszulTensorDifferential (n n' : ℤ) (h : n' = n + 1) : KX r E g n →ₗ[A] KX r E g n' where
  toFun v J m := koszulSign₃ g J • (E.d (n + 1 + g + J.card) m.1).hom (v J ⟨_, rfl⟩) +
    ∑ a, kc t J a • (if ha : a ∈ J then 0 else v (insert a J) ⟨m.1, degree_insert_eq g h ha m.2⟩)
  map_add' v v' := by
    funext J m
    simp only [Pi.add_apply, map_add, smul_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [smul_add]
  map_smul' c v := by
    funext J m
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, Finset.smul_sum]
    congr 1
    · rw [smul_comm]
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [smul_comm c]

theorem koszulTensorDifferential_apply (n n' : ℤ) (h : n' = n + 1) (v : KX r E g n) (J : Finset (Fin r)) (m : {m : ℤ // m = n' + 1 + g + J.card}) :
    koszulTensorDifferential E g t n n' h v J m = koszulSign₃ g J • (E.d (n + 1 + g + J.card) m.1).hom (v J ⟨_, rfl⟩) +
      ∑ a, kc t J a • (if ha : a ∈ J then 0 else v (insert a J) ⟨m.1, degree_insert_eq g h ha m.2⟩) := rfl
end Kos

section Signs
variable (t : Fin r → A)

theorem card_filter_lt_insert_of_notMem {J : Finset (Fin r)} {a b : Fin r} (ha : a ∉ J) :
    ({x ∈ insert a J | x < b}).card = ({x ∈ J | x < b}).card + (if a < b then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp

theorem koszulCoeff_mul_anticomm {J : Finset (Fin r)} {a b : Fin r} (ha : a ∉ J) (hb : b ∉ J) (hab : a ≠ b) :
    kc t J a * kc t (insert a J) b = -(kc t J b * kc t (insert b J) a) := by
  simp only [kc, card_filter_lt_insert_of_notMem ha, card_filter_lt_insert_of_notMem hb]
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [h, if_true, not_lt.2 h.le, if_false, pow_add, add_zero, pow_one]; ring
  · simp only [h, if_true, not_lt.2 h.le, if_false, pow_add, add_zero, pow_one]; ring

theorem sum_anti {M : Type*} [AddCommGroup M] (F : Fin r → Fin r → M) (h : ∀ a b, F a b = -F b a) (h0 : ∀ a, F a a = 0) :
    ∑ a, ∑ b, F a b = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => by simp [h p.1 p.2]) (fun p _ hp e => hp ?_) (by simp) (by simp)
  have : p.1 = p.2 := congrArg Prod.fst e |>.symm
  rw [show F p.1 p.2 = F p.1 p.1 by rw [← this], h0]
end Signs

section Complex
variable (E : Cx A) (g : ℤ) (t : Fin r → A)

theorem degree_insert_insert_eq {n : ℤ} {J : Finset (Fin r)} {a b : Fin r} (ha : a ∉ J) (hb : b ∉ insert a J) {m : ℤ}
    (hm : m = n + 1 + 1 + 1 + g + J.card) : m = n + 1 + g + (insert b (insert a J)).card := by
  rw [hm, card_insert_intCast_of_notMem hb, card_insert_intCast_of_notMem ha]; ring

theorem koszulTensorDifferential_sq_eq_zero (n : ℤ) (v : KX r E g n) (J : Finset (Fin r)) (m : {m : ℤ // m = n + 1 + 1 + 1 + g + J.card}) :
    koszulTensorDifferential E g t (n + 1) (n + 1 + 1) rfl (koszulTensorDifferential E g t n (n + 1) rfl v) J m = 0 := by
  let F : Fin r → Fin r → E.X m.1 := fun a b =>
    if ha : a ∈ J then 0 else if hb : b ∈ insert a J then 0 else
      (kc t J a * kc t (insert a J) b) • v (insert b (insert a J)) ⟨m.1, degree_insert_insert_eq g ha hb m.2⟩
  have hF : ∑ a, ∑ b, F a b = 0 := by
    refine sum_anti F (fun a b => ?_) (fun a => by simp [F])
    by_cases ha : a ∈ J
    · by_cases hb : b ∈ J
      · simp [F, ha, hb]
      · simp [F, ha]
    · by_cases hb : b ∈ insert a J
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · simp [F]
        · simp [F, ha, hb, hb']
      · have hb' : b ∉ J := fun k => hb (Finset.mem_insert_of_mem k)
        have hab : a ≠ b := fun e => hb (e ▸ Finset.mem_insert_self a J)
        have ha' : a ∉ insert b J := by simp [ha, hab]
        simp only [F, ha, hb, hb', ha', dite_false]
        rw [koszulCoeff_mul_anticomm t ha hb' hab, neg_smul, koszulTerm_congr v (Finset.insert_comm b a J)]
  rw [koszulTensorDifferential_apply, koszulTensorDifferential_apply E g t n (n + 1) rfl v J ⟨n + 1 + 1 + g + J.card, rfl⟩]
  simp only [map_add, map_sum, map_smul, Units.smul_def, map_zsmul, d_d_apply_eq_zero, smul_zero, zero_add, Finset.smul_sum, apply_dite,
    map_zero]
  refine Eq.trans ?_ hF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ J
  · simp [F, ha]
  · simp only [ha, dite_false]
    rw [koszulTensorDifferential_apply, koszulSign_insert g ha, d_koszulTerm_congr v (insert a J) (k := n + 1 + 1 + g + J.card) (k' := n + 1 + g + (insert a J).card)
      (degree_insert_eq g rfl ha rfl) rfl m.1]
    simp only [F, ha, dite_false, smul_add, Finset.smul_sum, Units.smul_def, Units.val_neg, neg_smul, smul_neg]
    rw [smul_comm ((koszulSign₃ g J : ℤ)) (kc t J a), add_neg_cancel_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [smul_smul]

def kos : Cx A where
  X n := ModuleCat.of A (KX r E g n)
  d n n' := if h : n' = n + 1 then ModuleCat.ofHom (koszulTensorDifferential E g t n n' h) else 0
  shape n n' h := dif_neg (by simpa [eq_comm] using h)
  d_comp_d' n n' n'' h h' := by
    simp only [ComplexShape.up_Rel] at h h'
    subst h h'
    rw [dif_pos rfl, dif_pos rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => funext fun J => funext fun m => koszulTensorDifferential_sq_eq_zero E g t n v J m)

theorem kos_d' (n : ℤ) : (kos E g t).d n (n + 1) = ModuleCat.ofHom (koszulTensorDifferential E g t n (n + 1) rfl) := dif_pos rfl

theorem kos_d_ap (n : ℤ) (v : KX r E g n) : ((kos E g t).d n (n + 1)).hom v = koszulTensorDifferential E g t n (n + 1) rfl v := by
  rw [kos_d']; rfl

theorem kos_d_ne {n n' : ℤ} (h : n' ≠ n + 1) : (kos E g t).d n n' = 0 := dif_neg h

theorem kos_dif (n : ℤ) : dif (kos E g t) n (n + 1) = koszulTensorDifferential E g t n (n + 1) rfl := by
  unfold dif; rw [kos_d']; rfl

theorem kos_dif_ne {n n' : ℤ} (h : n' ≠ n + 1) : dif (kos E g t) n n' = 0 := by
  unfold dif; rw [kos_d_ne E g t h]; rfl

variable {E g t}

theorem phi_congr {B : Cx A} (φ : Finset (Fin r) → Mat B E) (J : Finset (Fin r)) (i : ℤ) {k k' : ℤ} (h : k = k') (m : ℤ) (b : B.X i) :
    (E.d k m).hom (φ J i k b) = (E.d k' m).hom (φ J i k' b) := by subst h; rfl

def Ψ {B : Cx A} (φ : Finset (Fin r) → Mat B E) (hφ : ArtinAllFields.EF.BlockStep₂.IsKos g t φ) : sh B ⟶ kos E g t where
  f n := ModuleCat.ofHom
    { toFun := fun c J m => φ J (n + 1) m.1 (c ⟨n + 1, rfl⟩)
      map_add' := fun c c' => by funext J m; simp
      map_smul' := fun a c => by funext J m; simp }
  comm' n n' e := by
    simp only [ComplexShape.up_Rel] at e; subst e
    rw [kos_d', sh_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun c => funext fun J => funext fun m => ?_)
    show koszulTensorDifferential E g t n (n + 1) rfl (fun J m => φ J (n + 1) m.1 (c ⟨n + 1, rfl⟩)) J m = φ J (n + 1 + 1) m.1 (-(B.d (n + 1) (n + 1 + 1)).hom (c ⟨n + 1, rfl⟩))
    rw [koszulTensorDifferential_apply]
    set b := c ⟨n + 1, rfl⟩
    have k := LinearMap.congr_fun (hφ J (n + 1) m.1 (by rw [m.2]; ring)) b
    have hk : φ J (n + 1 + 1) m.1 ((B.d (n + 1) (n + 1 + 1)).hom b) =
        (g + J.card).negOnePow • (E.d (n + 1 + (g + J.card)) m.1).hom (φ J (n + 1) (n + 1 + (g + J.card)) b) +
        ∑ a ∈ Jᶜ, ((-1) ^ {x ∈ J | x < a}.card * t a) • φ (insert a J) (n + 1) m.1 b := by
      simp [ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, dif] at k
      exact sub_eq_iff_eq_add'.1 k
    have hs : ∑ a, kc t J a • (if ha : a ∈ J then 0 else φ (insert a J) (n + 1) m.1 b) =
        -∑ a ∈ Jᶜ, ((-1) ^ {x ∈ J | x < a}.card * t a) • φ (insert a J) (n + 1) m.1 b := by
      rw [← Finset.sum_add_sum_compl J, Finset.sum_eq_zero (fun a ha => by simp [ha]), zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [dif_neg (Finset.mem_compl.1 ha), kc, neg_smul]
    show koszulSign₃ g J • (E.d (n + 1 + g + J.card) m.1).hom (φ J (n + 1) (n + 1 + g + J.card) b) +
      ∑ a, kc t J a • (if ha : a ∈ J then 0 else φ (insert a J) (n + 1) m.1 b) = _
    rw [hs, map_neg, hk, phi_congr φ J (n + 1) (show n + 1 + g + (J.card : ℤ) = n + 1 + (g + J.card) by ring), koszulSign₃, Units.neg_smul,
      neg_add]

variable {E' : Cx A}
def kosMap (em : E ⟶ E') : kos E g t ⟶ kos E' g t where
  f n := ModuleCat.ofHom
    { toFun := fun v J m => (em.f m.1).hom (v J m)
      map_add' := fun v v' => by funext J m; simp
      map_smul' := fun a v => by funext J m; simp }
  comm' n n' e := by
    simp only [ComplexShape.up_Rel] at e; subst e
    rw [kos_d', kos_d']
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : KX r E g n) => funext fun J => funext fun m => ?_)
    show koszulTensorDifferential E' g t n (n + 1) rfl (fun J m => (em.f m.1).hom (v J m)) J m = (em.f m.1).hom (koszulTensorDifferential E g t n (n + 1) rfl v J m)
    rw [koszulTensorDifferential_apply, koszulTensorDifferential_apply, map_add, map_sum, Units.smul_def, Units.smul_def, map_zsmul, comm_ap]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    split_ifs <;> simp

@[simp] theorem kosMap_f (em : E ⟶ E') (n : ℤ) (v : KX r E g n) : ((kosMap (g := g) (t := t) em).f n).hom v = fun J m => (em.f m.1).hom (v J m) := rfl

theorem lin_pow {ε : ArtinAllFields.EF.BlockStep₂.DegreewiseAddEnd E} {ϖ : A} (h : ε.Lin ϖ) (k : ℕ) (i : ℤ) (v : E.X i) : ε i (ϖ ^ k • v) = ϖ ^ k • ε i v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, h, ih, mul_smul]

theorem sgn_smul {M : Type} [AddCommGroup M] [Module A M] (c : ℕ) (a : A) (x : M) :
    ((-1) ^ c * a) • x = ((-1 : ℤ) ^ c) • (a • x) := by
  rw [mul_smul, ← Int.cast_smul_eq_zsmul A]; push_cast; rfl

def koszulTensorEnd (ε : Finset (Fin r) → ArtinAllFields.EF.BlockStep₂.DegreewiseAddEnd E) (hch : ∀ J, (ε J).IsChainEndomorphism) (ϖ : A) (hlin : ∀ J, (ε J).Lin ϖ)
    (hkos : ∀ J a i v, ε J i (t a • v) = t a • ε (insert a J) i v) (j : ℕ) :
    AdditiveChainMapModIdeal (kos E g t) (kos E g t) (Ideal.span {ϖ} ^ j) (Ideal.span {ϖ} ^ j) where
  f n :=
    { toFun := fun (v : KX r E g n) J m => ε J m.1 (v J m)
      map_zero' := by funext J m; exact map_zero _
      map_add' := fun v v' => by funext J m; exact map_add _ _ _ }
  d n n' v := by
    change KX r E g n at v
    by_cases e : n' = n + 1
    · subst e
      rw [kos_dif]
      funext J m
      show ε J m.1 (koszulTensorDifferential E g t n (n + 1) rfl v J m) = koszulTensorDifferential E g t n (n + 1) rfl (fun J m => ε J m.1 (v J m)) J m
      rw [koszulTensorDifferential_apply, koszulTensorDifferential_apply, map_add, map_sum, Units.smul_def, Units.smul_def, map_zsmul]
      have := hch J (n + 1 + g + J.card) m.1 (v J ⟨_, rfl⟩)
      simp only [dif] at this
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · simp
      · rw [kc, neg_smul, map_neg, sgn_smul, map_zsmul, hkos, neg_smul, sgn_smul]
    · rw [kos_dif_ne E g t e]
      exact map_zero _
  sm n v hv := by
    obtain ⟨w, rfl⟩ := (mem_pow_iff ϖ j v).1 hv
    refine (mem_pow_iff ϖ j _).2 ⟨fun J m => ε J m.1 (w J m), ?_⟩
    funext J m
    show (ϖ ^ j • fun J (m : {m : ℤ // m = n + 1 + g + J.card}) => ε J m.1 (w J m)) J m = ε J m.1 ((ϖ ^ j • w) J m)
    exact (lin_pow (hlin J) j m.1 (w J m)).symm

end Complex

end ArtinAllFieldsProofs.KoszulConeDescent
