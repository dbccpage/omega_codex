import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KoszulCochains.Smooth
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KoszulCochains.Wedge

noncomputable section
namespace ArtinSoluble.C.Zeta.KoszulCochains
open Classical
variable {K : Type} [Field K] [NumberField K] {Cn T D : Set (Pl K)} (Mx : Set (Pl K)) {A F Λ : Type}
  [CommGroup A] [CommRing Λ] [CommRing F] (χ : Ray T A) (e : A →* Λ) (B : AddSubgroup F) (ℓ : A → F) {m : ℕ}

def aug : Ideal Λ := .span (Set.range fun a => e a - 1)

theorem mem_aug (a : A) : e a - 1 ∈ aug e := Ideal.subset_span ⟨a, rfl⟩

structure Good (W : Finset (Pl K)) (k : ℕ) (ψ : UnitsAt Cn → A) (ρ : F) (L : Kˣ → Fin (m + 1) → F)
    (E : (Fin m → UnitsAt Cn) → (K × UnitsAt Cn → Λ) →+ F) : Prop where
  sm : IsSmoothCharComponent Cn Mx 1 χ
  twist : ∀ g : UnitsAt Cn, g.1 ∈ UnitsAt Tᶜ → ψ g = (∏ v ∈ W, χ.loc v g) * ∏ᶠ v ∈ Cn, χ.loc v g
  small : ∀ g φ, IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ → (∀ z, φ z ∈ aug e ^ (k + 1)) → E g φ ∈ B
  zero : ∀ g φ, IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ → (∀ y, φ (0, y) = 0) → wedge (del fun g => e (ψ g)) E g φ = 0
  lead : ∀ g φ, IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ → ∀ (a : Fin k → A) b, (∀ y, φ (0, y) = e b * ∏ i, (e (a i) - 1)) →
    wedge (del fun g => e (ψ g)) E g φ - (ρ * ∏ i, ℓ (a i)) * (Matrix.of fun i => L (g i)).det ∈ B

def op (v : Pl K) (ψ : UnitsAt Cn → A) : UnitsAt Cn → (K × UnitsAt Cn → Λ) →+ K × UnitsAt Cn → Λ :=
  cup fun g z => e (ψ g / χ.loc v g) * negLocalCoboundary χ e v g z.1

variable {Mx B ℓ} {W : Finset (Pl K)} {v : Pl K} {k : ℕ} {ψ : UnitsAt Cn → A} {ρ : F} {L : Kˣ → Fin (m + 1) → F}
  {E : (Fin m → UnitsAt Cn) → (K × UnitsAt Cn → Λ) →+ F}

theorem isPeriodicBoundedSupport_op (hv : v ∉ Cn) (ψ g) {φ} (h : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ) : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ ↑(insert v W)) (op χ e v ψ g φ) :=
  ((te_singleton_coc_of_not_mem χ e hv g).map (e (ψ g / χ.loc v g) * ·) (mul_zero _)).mul (h.smul g)

theorem del_op (g φ) : wedge (del fun g => e (ψ g / χ.loc v g)) (wedge (op χ e v ψ) E) g φ =
    -wedge (op χ e v ψ) (wedge (del fun g => e (ψ g)) E) g φ := by
  rw [op, del_cup (χ := fun g : UnitsAt Cn => e (χ.loc v g))]
  · simp only [← map_mul e, mul_div_cancel]
  · intro a b; ext z
    have := localCocycle_mul χ e (v := v) a b z.1
    rw [mul_comm, localCocycle_mul] at this
    simp only [del_apply, smul_eq]; linear_combination -this

variable {χ e}

theorem Good.small_op (h : Good Mx χ e B ℓ (insert v W) k ψ ρ L E) (hv : v ∉ Cn) (g φ) (t : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ)
    (hφ : ∀ z, φ z ∈ aug e ^ k) : wedge (op χ e v ψ) E g φ ∈ B :=
  alt_mem B fun i => h.small _ _ (isPeriodicBoundedSupport_op χ e hv _ _ t) fun z => by
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (mem_aug e _))
      (Ideal.mul_mem_left _ _ (by simpa using sub_mem (mem_aug e (inv χ v z.1)) (mem_aug e (χ.loc v (g i))))))) (hφ _)

theorem Good.step (h : Good Mx χ e B ℓ (insert v W) (k + 1) ψ ρ L E) (hv : v ∉ Cn) (hW : v ∉ W) :
    Good Mx χ e B ℓ W k (fun g => ψ g / χ.loc v g) (-ρ) (fun x => Fin.cons (ℓ (χ.loc v x)) (L x)) (wedge (op χ e v ψ) E) where
  sm := h.sm
  twist g hg := by rw [h.twist g hg, Finset.prod_insert hW, mul_assoc, mul_div_cancel_left]
  small := h.small_op hv
  zero g φ t h0 := by
    rw [del_op, wedge_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ => by
      rw [h.zero _ _ (isPeriodicBoundedSupport_op χ e hv _ _ t) (by simp [op, cup_apply, h0]), mul_zero]
  lead g φ t a b h0 := by
    convert neg_mem (alt_mem B fun i => h.lead (g ∘ Fin.succAbove i) _ (isPeriodicBoundedSupport_op χ e hv ψ (g i) t) (Fin.cons (χ.loc v (g i)) a)
      (ψ (g i) / χ.loc v (g i) * b) fun y => by simp [op, cup_apply, h0, Fin.prod_univ_succ]; ring) using 1
    rw [del_op, wedge_apply, Matrix.det_succ_column_zero, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.submatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ, Function.comp_apply]
    ring

variable {g : UnitsAt Cn} {N : ℤ} {u : Fin m → UnitsAt Cn} {a : Pl K →₀ ℤ}

theorem Good.sum (h : Good Mx χ e B ℓ (insert v W) k ψ ρ L E) (hC : Cn.Finite) (hg : Gen D v g.1 N)
    (hu : ∀ i, (u i).1 ∈ UnitsAt Dᶜ) (hD : insert v D = (T \ Cn) \ W) (ha : a v = 0) :
    ∑ j ∈ Finset.Ioc (-N) 0, E u (phi χ e (insert v W) (a + .single v j)) = wedge (op χ e v ψ) E (Fin.cons g u) (phi χ e W a) -
      wedge (del fun g => e (ψ g)) E (Fin.cons g u) fun z => ind v z.1 * phi χ e W a z := by
  have hv := hD.le (Set.mem_insert _ _)
  have off (w) (hw : w ∈ Tᶜ ∪ W) : w ∉ insert v D := by rw [hD]; grind
  have un : ∀ i, ((Fin.cons g u : Fin (m + 1) → UnitsAt Cn) i).1 ∈ UnitsAt (Tᶜ ∪ W) :=
    Fin.cases (mem_unitsAt.2 fun w hw => hg.off w (off w hw)) fun i w hw => hu i w fun k => off w hw (.inr k)
  trans wedge (fun g : UnitsAt Cn => .mulLeft fun z => (ind v z.1 - ind v (g.1 * z.1)) * e (inv χ v z.1)) E
    (Fin.cons g u) (phi χ e W a)
  · rw [wedge_cons _ _ fun i => by 
      ext z; simp [show (ind v ((u i).1 * z.1) : Λ) = ind v z.1 from if_congr (by simp [hu i v hg.new]) rfl rfl],
      ← map_sum, ← hg.self]
    congr 1; ext z
    rw [Finset.sum_apply]
    exact sum_phi χ e hv.2 hv.1.1 ha (hg.self ▸ hg.pos) z
  generalize (Fin.cons g u : Fin (m + 1) → UnitsAt Cn) = x at un
  simp only [wedge_apply, ← Finset.sum_sub_distrib, ← mul_sub, ← map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; ext z
  simp only [AddMonoidHom.coe_mulLeft, Pi.mul_apply, Pi.sub_apply, op, cup_apply, del_apply]
  rw [← phi_smul χ e hC (un i) a z, h.twist _ fun w hw => un i w (.inl hw), Finset.prod_insert hv.2,
    mul_assoc (χ.loc v _), mul_div_cancel_left]
  simp only [negLocalCoboundary, map_mul e, smul_eq]; ring

theorem Good.last (h : Good Mx χ e B ℓ (insert v ∅) 0 ψ ρ L E) (hC : Cn.Finite) (hT : Cn ⊆ T) (hg : Gen D v g.1 N)
    (hu : ∀ i, (u i).1 ∈ UnitsAt Dᶜ) (hD : insert v D = T \ Cn) (ha : a v = 0) :
    ∑ j ∈ Finset.Ioc (-N) 0, E u (phi χ e (insert v ∅) (a + .single v j)) +
      ρ * (Matrix.of fun i => L ((Fin.cons g u : Fin (m + 1) → UnitsAt Cn) i)).det ∈ B := by
  have hv := (hD.le (Set.mem_insert _ _)).2
  rw [h.sum hC hg hu (by simpa) ha]
  generalize (Fin.cons g u : Fin (m + 1) → UnitsAt Cn) = x
  have t := isPeriodicBoundedSupport_phi χ e hT h.sm (W := ∅) (by simp) a
  have t1 : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ ↑(insert v (∅ : Finset (Pl K)))) fun z => (ind v z.1 * box Tᶜ a z.1 : Λ) :=
    (isPeriodicBoundedSupport_ind (Λ := Λ) (Mx := Mx) (N := 1) hv).mul (by rw [Finset.coe_empty, Set.union_empty]; exact isPeriodicBoundedSupport_box (Set.compl_subset_compl.2 hT) a)
  have (φ) (t : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ ↑(insert v (∅ : Finset (Pl K)))) φ) (hφ : ∀ z, φ z ∈ aug e) :
      wedge (del fun g => e (ψ g)) E x φ ∈ B :=
    alt_mem B fun i => h.small _ _ ((t.smul (x i)).map₂ t (e (ψ (x i)) * · - ·) (by simp)) fun z => by
      rw [zero_add, pow_one]; exact sub_mem (Ideal.mul_mem_left _ _ (hφ _)) (hφ _)
  replace := this ((fun z => ind v z.1 * phi χ e ∅ a z) - fun z => ind v z.1 * box Tᶜ a z.1)
    (((isPeriodicBoundedSupport_ind hv).mul t).map₂ t1 (· - ·) (sub_zero _)) fun z => by
      rw [Pi.sub_apply, ← mul_sub, phi, Finset.prod_empty, one_mul, ← mul_sub_one]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mem_aug e _))
  convert sub_mem (sub_mem (h.small_op hv x _ t (by simp)) this) (h.lead x _ t1 1 1 (by simp [box, IsBoundedByDivisor])) using 1
  rw [map_sub, Fin.prod_univ_zero]; ring

theorem exists_gen' (hv : v ∉ D) (h : ∀ w ∈ Cn, w ∉ insert v D) (hu : IsUnitBasis D fun i => (u i).1) :
    ∃ (g : UnitsAt Cn) (N : ℤ), Gen D v g.1 N ∧
      IsUnitBasis (insert v D) fun i => ((Fin.cons g u : Fin (m + 1) → UnitsAt Cn) i).1 := by
  obtain ⟨g, N, hg⟩ := exists_gen hv
  refine ⟨⟨g, mem_unitsAt.2 fun w hw => hg.off w (h w hw)⟩, N, hg, ?_⟩
  convert hg.basis hu using 1
  exact funext (Fin.cases rfl fun _ => rfl)

def shift (m r : ℕ) : Fin m ⊕ Fin (r + 1) ≃ Fin (m + 1) ⊕ Fin r where
  toFun := Sum.elim (fun i => .inl i.succ) (Fin.cons (.inl 0) .inr)
  invFun := Sum.elim (Fin.cons (.inr 0) .inl) fun i => .inr i.succ
  left_inv := Sum.rec (fun _ => rfl) (Fin.cases rfl fun _ => rfl)
  right_inv := Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl

theorem main (Mx : Set (Pl K)) (F : Type) [CommRing F] (hT : T.Finite) (hC : Cn ⊆ T) {r : ℕ} {S : Fin r → Pl K}
    (inj : Function.Injective S) (hS : ∀ j, S j ∈ W) (card : W.card = r + 1) (hW : ↑W ⊆ T \ Cn) (hD : D = (T \ Cn) \ W)
    (hu : IsUnitBasis D fun i => (u i).1) :
    ∃ (R : _) (x : Fin (m + 1) ⊕ Fin r → Kˣ), Reps Cn D R ∧ IsUnitBasis (T \ Cn) x ∧
      ∀ {A Λ : Type} [CommGroup A] [CommRing Λ] {χ : Ray T A} {e : A →* Λ} {B : AddSubgroup F} {ℓ ψ ρ L}
        {E : (Fin m → UnitsAt Cn) → (K × UnitsAt Cn → Λ) →+ F}, Good Mx χ e B ℓ W r ψ ρ L E →
        ∑ a ∈ R, E u (phi χ e W a) + (-1) ^ r * classNo (T \ Cn) * ρ *
          (Matrix.of fun i => Sum.elim (L (x i)) fun j => ℓ (χ.loc (S j) (x i))).det ∈ B := by
  induction r generalizing m W D with
  | zero =>
    obtain ⟨v, rfl⟩ : ∃ v, W = insert v ∅ := Finset.card_eq_one.1 card
    have hv : v ∈ T \ Cn := hW (by simp)
    have hD' : insert v D = T \ Cn := by subst hD; ext; simp; grind
    obtain ⟨g, N, hg, hb⟩ := exists_gen' (v := v) (by simp [hD]) (by rw [hD']; grind) hu
    obtain ⟨R', h1, h2⟩ := exists_reps (Cn := Cn) (D := insert v D) (hT.subset (by rw [hD']; grind))
    obtain ⟨R, hR, sum⟩ := hg.reps hv.2 h1
    rw [hD'] at hb h2
    refine ⟨R, _, hR, basis_comp hb (Equiv.sumEmpty _ _), fun h => ?_⟩
    convert sum_mem fun a ha => h.last (hT.subset hC) hC hg hu.mem hD' (h1.prime a ha v (by simp)) using 1
    rw [sum, Finset.sum_add_distrib, Finset.sum_const, h2, nsmul_eq_mul, pow_zero, one_mul, mul_assoc,
      ← Matrix.det_submatrix_equiv_self (Equiv.sumEmpty (Fin (m + 1)) (Fin 0))]
    congr 4; ext i (j | j)
    exacts [rfl, j.elim0]
  | succ r ih =>
    have hv := hW (hS 0)
    obtain ⟨W, new, rfl⟩ : ∃ W', S 0 ∉ W' ∧ insert (S 0) W' = W := ⟨_, W.notMem_erase _, Finset.insert_erase (hS 0)⟩
    replace card : W.card = r + 1 := by simpa [new] using card
    replace hW : ↑W ⊆ T \ Cn := .trans (by simp) hW
    have hD' : insert (S 0) D = (T \ Cn) \ W := by clear ih; subst hD; ext; simp; grind
    obtain ⟨g, N, hg, hb⟩ := exists_gen' (v := S 0) (by simp [hD]) (fun w hw k => (hD'.le k).1.2 hw) hu
    obtain ⟨R', x, h1, hx, H⟩ := ih (inj.comp (Fin.succ_injective _))
      (fun j => by simpa [inj.eq_iff] using hS j.succ) card hW hD' hb
    obtain ⟨R, hR, sum⟩ := hg.reps hv.2 h1
    refine ⟨R, _, hR, basis_comp hx (shift _ _), fun h => ?_⟩
    convert H (h.step hv.2 new) using 2
    · rw [sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [h.sum (hT.subset hC) hg hu.mem hD' (h1.prime a ha _ (by simp)),
        h.zero _ _ ((isPeriodicBoundedSupport_ind hv.2).mul (isPeriodicBoundedSupport_phi _ _ hC h.sm (fun w hw => (hW hw).2) a)) fun y => by
          rw [phi_zero _ _ (Finset.card_pos.1 (by omega)), mul_zero], sub_zero]
    · rw [← Matrix.det_submatrix_equiv_self (shift (m + 1) r)]
      congr 1
      · ring
      congr 1; ext i (j | j)
      · rfl
      · cases j using Fin.cases <;> rfl

theorem diff_eq (l : Λ →+ F) {f : A → F} (hl : ∀ b, l (e b) = f b) (r a b) :
    l (e b * ∏ i, (e (a i) - 1)) = diff f r a b := by
  induction r generalizing b with
  | zero => simp [diff, hl]
  | succ r ih => rw [diff, ← ih, ← ih, ← map_sub, Fin.prod_univ_succ, map_mul e]; simp only [Fin.tail]; congr 1; ring

theorem aug_pow (l : MonoidAlgebra ℤ A →+ F) {f : A → F} (hl : ∀ b, l (.of ℤ A b) = f b) (h : ∀ a b, diff f k a b ∈ B)
    {x} (hx : x ∈ aug (MonoidAlgebra.of ℤ A) ^ k) : l x ∈ B := by
  suffices ∀ y, l (y * x) ∈ B by simpa using this 1
  rw [aug, Ideal.span, Submodule.span_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := Set.mem_pow_iff_prod.1 hx
    choose a ha using hc
    intro y
    induction y using MonoidAlgebra.induction_on
    · simp only [← ha, diff_eq l hl, h]
    · rw [add_mul, map_add]; exact add_mem ‹_› ‹_›
    · rw [smul_mul_assoc, map_zsmul]; exact zsmul_mem ‹_› _
  | zero => simp
  | add _ _ _ _ h h' => intro y; rw [mul_add, map_add]; exact add_mem (h y) (h' y)
  | smul c _ _ h => intro y; rw [smul_eq_mul, ← mul_assoc]; exact h _

theorem pole {F : Type} [NormedField F] [IsUltrametricDist F] {n r : ℕ} {C : ℕ → ℝ} {ρ : F}
    {L : Kˣ → Fin (n + 1) → F} {E} (hE : IsCochain Cn Mx C ρ L E) (hT : T.Finite) (hC : Cn ⊆ T)
    (u : Fin n → UnitsAt Cn) (hu : IsUnitBasis ∅ fun i => (u i).1) (S : Fin (r + 1) → Pl K) (inj : Function.Injective S)
    (hS : Set.range S = T \ Cn) :
    ∃ (R : Finset (Pl K →₀ ℤ)) (x : Fin (n + 1) ⊕ Fin r → Kˣ) (s : ℤˣ), IsClasses Cn R ∧ IsUnitBasis (T \ Cn) x ∧
      ∀ (A : Type) [CommGroup A] (χ : Ray T A), (∀ v ∈ Mx, ∀ x ∈ UnitsAt Cn, χ.loc v x = 1) →
      ∀ (f ℓ : A → F) (c : F) (δ : ℝ), (∀ a b, ‖diff f r a b - c * ∏ i, ℓ (a i)‖ ≤ δ) →
        ‖∑ a ∈ R, E u (χ.test Cn f a) - c * (s : ℤ) * (classNo (T \ Cn) * ρ *
          (Matrix.of fun i => Sum.elim (L (x i)) fun j => ℓ (χ.loc (S j.succ) (x i))).det)‖ ≤ C 1 * δ := by
  let W := Finset.univ.image S
  have hW : ↑W = T \ Cn := by simp [W, hS]
  obtain ⟨R, x, hR, hx, H⟩ := main (W := W) Mx F hT hC (inj.comp (Fin.succ_injective _)) (by simp [W])
    (by simp [W, Finset.card_image_of_injective _ inj]) hW.le (by simp [hW]) hu
  refine ⟨R, x, (-1) ^ (r + 1), hR.isClasses, hx, fun A _ χ hχ f ℓ c δ hf => ?_⟩
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (hf 1 1)
  have tb := isPeriodicBoundedSupport_box (Cn := Cn) (Mx := Mx) (N := 1) (Λ := F) le_rfl 0
  let ball (δ : ℝ) (h : 0 ≤ δ) : AddSubgroup F :=
    ⟨⟨⟨{x | ‖x‖ ≤ δ}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simpa⟩, by simp⟩
  let B := ball (C 1 * δ) ((norm_nonneg _).trans
    (hE.bound 1 _ ((tb.map (fun _ => (0 : F)) rfl).isTest le_rfl) δ fun _ => by simpa))
  obtain ⟨l, hl⟩ : ∃ l : MonoidAlgebra ℤ A →+ F, ∀ b, l (.of ℤ A b) = f b :=
    ⟨MonoidAlgebra.liftNC (Int.castAddHom F) f, by simp⟩
  let E' (g) := (E g).toAddMonoidHom.comp (l.compLeft (K × UnitsAt Cn))
  have test {φ} (t : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ) : IsTest Cn Mx 1 fun z => l (φ z) :=
    (t.map l l.map_zero).isTest fun w h => hW ▸ (em' (w ∈ T)).imp_right fun k => ⟨k, h⟩
  have cobd (g) {φ c} (t : IsPeriodicBoundedSupport Cn Mx 1 (Tᶜ ∪ W) φ) (h : ∀ y, φ (0, y) = c) :
      wedge (del fun _ => MonoidAlgebra.of ℤ A 1) E' g φ = l c * ρ * (Matrix.of fun i => L (g i)).det := by
    rw [← hE.cobd g _ (l c) (test t) (by simp [h]), wedge_apply, map_one]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (E _) (funext fun z => ?_))
    simp [del_apply, pull, smul_eq]
  have G : Good Mx χ (MonoidAlgebra.of ℤ A) B ℓ W r (fun _ => 1) (c * ρ) L E' := by
    refine ⟨smCon χ (hT.subset hC) (by simpa), fun g hg => ?_, fun g φ t h => ?_, fun g φ t h => by rw [cobd g t h]; simp,
      fun g φ t a b h => ?_⟩
    · rw [← finprod_mem_coe_finset, hW, prod_loc χ hT hC hg]
    · refine hE.bound g _ (test t) δ fun z => aug_pow (B := ball δ δ0) l hl (fun a b => ?_) (h z)
      simpa [diff] using (ball δ δ0).sub_mem (hf (Fin.tail a) (b * a 0)) (hf (Fin.tail a) b)
    · have (d : F) (hd : ‖d‖ ≤ δ) : d * ρ * (Matrix.of fun i => L (g i)).det ∈ B := by
        have t := tb.map (d * ·) (mul_zero _)
        have (x : K) : ‖d * box Cnᶜ 0 x‖ ≤ δ := by unfold box; split_ifs <;> simpa
        rw [← hE.cobd g _ d (t.isTest le_rfl) (by simp [box, IsBoundedByDivisor])]
        exact alt_mem B fun i => hE.bound _ _ (((t.smul (g i)).map₂ t (· - ·) (sub_zero _)).isTest le_rfl) δ
          fun z => (ball δ δ0).sub_mem (this _) (this _)
      convert this _ (hf a b) using 1
      rw [cobd g t h, diff_eq l hl]; ring
  refine le_of_eq_of_le (congrArg norm ?_) (H G)
  rw [sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => congrArg (E u) (test_eq χ _ hC hW (by simp [W]) l l.map_zero hl a)
  · simp only [Function.comp_apply]; push_cast; ring

end ArtinSoluble.C.Zeta.KoszulCochains
