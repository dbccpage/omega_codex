import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Coordinates
namespace ArtinSoluble.L.Purity₂.Glue
open PreBlocks
variable {k Γ m ι : Type} [Field k] [Group Γ] {B : Blocks k Γ} {N M L L₁ L₂ : Subgroup Γ} {χ ψ ν : Γ → kˣ} {h b : B.S}
  {f g : B.Pt → k} {x y d : B.Pt} {U : Submodule k B.Pt}

theorem anti (le : M ≤ L) : pts B L ≤ pts B M := fun _ a l h => a l (le h)

theorem orb_eq_of_nonSplit (ns : NonSplit N L b) (a : N ≤ M) (c : M ≤ L) : orb M b = orb L b :=
  Set.ext fun _ => ⟨fun ⟨l, h, e⟩ => ⟨l, c h, e⟩, fun ⟨l, h, e⟩ => e ▸ (ns l h).imp fun _ => And.imp_left (a ·)⟩

theorem up (le : M ≤ L) (o : orb M b = orb L b) (e : ∀ g ∈ M, χ g = ψ g) :
    (∀ φ, B.IsRow L χ b φ → B.IsRow M ψ b φ) ∧ ∀ e, B.IsCol L χ b e → B.IsCol M ψ b e :=
  ⟨fun _ a => ⟨fun l h r => by simp [a.eig l (le h) r, e l h], o ▸ a.on⟩, fun _ a => ⟨a.mem, fun l h => e l h ▸ a.eig l (le h), o ▸ a.on⟩⟩

theorem same (le : M ≤ L) (o : orb M b = orb L b) (a : IsChar L χ) (c : IsChar M ψ) (e : SameAt M b χ ψ) : ∃ c : B.X → k,
    (∀ (φ : B.X → k) (e : B.Pt), (c⁻¹ * φ) • c • e = φ • e) ∧ (∀ φ, B.IsRow L χ b φ → B.IsRow M ψ b (c⁻¹ * φ)) ∧
      ∀ e, B.IsCol L χ b e → B.IsCol M ψ b (c • e) := by
  obtain ⟨c, n, p, q⟩ := exists_same (fun x i y j => a x (le i) y (le j)) c e
  have := up (χ := χ) le o fun _ _ => rfl
  exact ⟨c ∘ B.slot, fun _ _ => by ext; simp [smul_smul, inv_mul_eq_div, n], fun _ a => (p _).1 (this.1 _ a), fun _ a => (q _).1 (this.2 _ a)⟩

theorem mem {φ e} (a : B.IsRow L χ b φ) (c : B.IsCol L χ b e) : φ • e ∈ B.dirs L χ {b} := Submodule.subset_span ⟨b, rfl, _, _, a, c, rfl⟩

theorem weight {φ e l} (a : B.IsRow L χ b φ) (c : B.IsCol L ψ h e) (hl : l ∈ L) : tr l⁻¹ (φ • e) = (ψ l / χ l : k) • φ • e := by
  ext r; simp [tr, a.eig l hl r, c.eig l hl r]; module

def org (L M : Subgroup Γ) (T : Set B.S) : Submodule k B.Pt := pts B L ⊔ (pts B M ⊓ .pi {r | B.slot r ∉ T} ⊥)

theorem org_le_pts {T : Set B.S} (le : M ≤ L) : org L M T ≤ pts B M := sup_le (anti le) inf_le_left

theorem dirs_le_org_of_orb_eq (o : orb M h = orb L h) : B.dirs M χ {h} ≤ org N M (orb L h) := fun _ a =>
  Submodule.mem_sup_right ⟨dirs_le_pts a, by rw [← o]; exact on_orb_of_mem_dirs a⟩

theorem poly_mix (p : PolyOn U 0 f) (hd : d ∈ U) (hy : y ∈ U) : PolyOn U 0 (mix f · d y) := fun a ha b hb => by
  choose P e using fun a ha => p a ha b hb
  exact ⟨P _ ha * P _ (add_mem (add_mem ha hd) hy) - P _ (add_mem ha hd) * P _ (add_mem ha hy), fun t => by
    simp [← e, mix, add_right_comm _ (t • b)]⟩

theorem symm' : mix f x d y = mix f x y d := by simp only [mix, add_right_comm x d]; ring

variable [CharZero k]

theorem mix_span (p : PolyOn U 0 f) (ne : ∃ x ∈ U, f x ≠ 0) (le : B.dirs L χ {b} ≤ U) (hd : d ∈ B.dirs L χ {b}) (hy : y ∈ U)
    (z : ∀ φ e, B.IsRow L χ b φ → B.IsCol L χ b e → ∀ x ∈ U, mix f x y (φ • e) = 0) : ∀ x ∈ U, mix f x d y = 0 := by
  induction hd using Submodule.closure_induction with
  | zero => simp [mix]
  | smul_mem c d h =>
    obtain ⟨_, rfl, φ, e, a, q, rfl⟩ := h
    simpa only [smul_assoc, symm' (d := y)] using
      z (c • φ) e ⟨fun l h r => by simp [a.eig l h r, mul_left_comm], fun r h => by simp [a.on r h]⟩ q
  | add d e hd he i j =>
    by_contra! n
    obtain ⟨x, hx, ne⟩ := ne
    obtain ⟨x, hx, n⟩ := PolyOn.exists_ne (U := U) (x := 0) (u := ![(mix f · (d + e) y), fun x => f (x + d)])
      (Fin.forall_fin_two.2 ⟨poly_mix p (le (add_mem hd he)) hy, fun a ha b hb => by simpa [add_right_comm a d] using p _ (add_mem ha (le hd)) b hb⟩)
      (Fin.forall_fin_two.2 ⟨by simpa using n, _, sub_mem hx (le hd), by simpa⟩)
    refine mul_ne_zero (n 0) (n 1) ?_
    simp only [mix, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, ← add_assoc] at i j ⊢
    linear_combination f (x + d + e) * i x hx + f x * j _ (add_mem hx (le hd))

theorem exists_mem_dirs_mix_eq (hf : B.IsForm L χ f) (hx : x ∈ pts B L) (hd : d ∈ pts B L) (hy : y ∈ pts B L) (on : B.VanishesOutsideSlots (orb L b) y) :
    ∃ y' ∈ B.dirs L χ {b}, mix f x d y = mix f x d y' := by
  have := hf.finite
  obtain ⟨z, hz, e⟩ := exists_mem_directions_sub_mem_null hf.isChar hy on
  have : ∀ x ∈ pts B L, f (x + y) = f (x + z) := fun x hx => hf.null _ _ (add_mem hx hy) (add_mem hx (dirs_le_pts hz)) (by simpa using e)
  exact ⟨z, hz, by simp only [mix, this _ hx, this _ (add_mem hx hd)]⟩

theorem curve (hf : B.IsForm L χ f) (hx : x ∈ pts B L) (hy : y ∈ pts B L) (hd : d ∈ pts B L) {c : k → B.Pt}
    (e : ∀ t, c t = x + t • y + t ^ 2 • d) : ∃ P : Polynomial k, ∀ t, f (c t) = P.eval t := by
  obtain ⟨P, h⟩ := hf.exists_poly hx (y := ![y, d]) (Fin.forall_fin_two.2 ⟨hy, hd⟩)
  exact ⟨P.aeval ![.X, .X ^ 2], fun t => by rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]; simp [← h, e, add_assoc]⟩

theorem mix_weight (hf : B.IsForm L χ f) {l : Γ} (cj : ∀ x ∈ pts B L, f (tr l x) = f x) (hx : x ∈ pts B L) (fx : tr l x = x) {φ e α β}
    (p : B.IsRow L χ b φ) (q : B.IsCol L χ b e) (p' : B.IsRow L χ h α) (q' : B.IsCol L χ h β) (n : mix f x (φ • e) (α • β) ≠ 0) (u v : k)
    (hu : tr l (φ • e) = u • φ • e) (hv : tr l (α • β) = v • α • β) : u * v = 1 := by
  have a := dirs_le_pts (mem p q)
  have c := dirs_le_pts (mem p' q')
  rw [← mul_eq_right₀ n]
  conv_rhs => rw [mix, ← cj _ (add_mem hx a), ← cj _ (add_mem hx c), ← cj _ (add_mem (add_mem hx a) c)]
  simp only [show ∀ x y : B.Pt, tr l (x + y) = tr l x + tr l y from fun _ _ => rfl, fx, hu, hv]
  rw [hf.affine _ _ _ _ (add_mem hx (Submodule.smul_mem _ u a)) p' q', add_right_comm x, hf.affine _ _ _ _ (add_mem hx c) p q,
    hf.affine _ _ _ _ hx p q, hf.affine _ _ _ _ hx p' q', symm', mix]
  ring

variable [IsAlgClosed k]

open scoped IsMulCommutative in
variable (k) in
theorem chars (le : L₁ ≤ L) (le₂ : L₂ ≤ L) (ab : ⁅L, L⁆ ≤ L₂) (sup : L₁ ⊔ L₂ = L) (odd : Odd (L₂.relIndex L)) :
    ∃ (I : Type) (_ : Fintype I) (ω : I → Γ → kˣ) (o : I), ω o = 1 ∧ Fintype.card I = L₂.relIndex L ∧ (∀ i, CharOf L₂ L (ω i)) ∧
      Lists (L₁ ⊓ L₂) L₁ ω ∧ ∀ i j, (∀ g ∈ L₁, (ω i g : k) ^ 2 = ω j g ^ 2) → i = j := by
  classical
  have cm : commutator L ≤ L₂.subgroupOf L := Subgroup.commutator_le.2 fun a _ b _ => ab (Subgroup.commutator_mem_commutator a.2 b.2)
  have : (L₂.subgroupOf L).Normal := by apply Subgroup.Normal.of_commutator_le; exact cm
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 cm
  obtain ⟨A, _, q, sq, ker, cd⟩ : ∃ (A : Type) (_ : CommGroup A) (q : L →* A), Function.Surjective q ∧ q.ker = L₂.subgroupOf L ∧ Nat.card A = L₂.relIndex L :=
    ⟨L ⧸ L₂.subgroupOf L, inferInstance, _, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _, rfl⟩
  rw [← cd] at odd ⊢
  have := Nat.finite_of_card_ne_zero odd.pos.ne'
  have top : (L₁.subgroupOf L).map q = ⊤ := by
    rw [← q.range_eq_top.2 sq, Subgroup.map_eq_range_iff, ker, ← sup]; exact Subgroup.codisjoint_subgroupOf_sup ..
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite (A →* kˣ)
  have c := (@Fintype.card_eq_nat_card _ this).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k)
  let ω (i : A →* kˣ) (g : Γ) := if h : g ∈ L then i (q ⟨g, h⟩) else 1
  have ch : ∀ i, CharOf L₂ L (ω i) := fun i => ⟨fun a ha b hb => by simp [ω, ha, hb, mul_mem ha hb, ← map_mul],
    fun g h => by simp [ω, le₂ h, show q ⟨g, le₂ h⟩ = 1 from ker.ge h]⟩
  have inj : ∀ i j, (∀ g ∈ L₁, (ω i g : k) ^ 2 = ω j g ^ 2) → i = j := fun i j h => by
    ext a
    obtain ⟨a, rfl⟩ := odd.coprime_two_right.pow_left_bijective.2 a
    obtain ⟨a, m, rfl⟩ := top.ge (Subgroup.mem_top a)
    simpa [ω] using h a m
  refine ⟨_, this, ω, 1, by ext; simp [ω], c, ch, ⟨inf_le_left, fun i => ⟨fun a p b q => (ch i).1 a (le p) b (le q), fun g h => (ch i).2 g h.2⟩,
    fun i j h => inj i j fun g m => by rw [h g m], ?_⟩, inj⟩
  rw [c, Subgroup.inf_relIndex_left, ← Subgroup.relIndex_subgroupOf le, ← ker, Subgroup.relIndex_ker, top, Subgroup.card_top]

variable [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k}

set_option maxHeartbeats 400000 in
theorem core (t : B.Tower N L χ F) (le₁ : L₁ ≤ L) (le₂ : L₂ ≤ L) (eM : L₁ ⊓ L₂ = M) (hN : N ≤ M) (ab : ⁅L, L⁆ ≤ M) (sup : L₁ ⊔ L₂ = L)
    (odd : Odd (L₂.relIndex L)) (ns : ∀ s : B.S, NonSplit M L s) (hν : CharOf N L₁ ν) (σ : ι → B.S) (s : m → ι)
    (big : Fintype.card m ≤ L₂.relIndex L) (triv : ∀ a, SameAt L₁ (σ a) ν 1)
    (pure : ∀ x ∈ org L₂ M (orb L h), B.PureAt M (χ * ν) h (F M ν) x)
    (c : ∀ a ω, CharOf L₂ L ω → ∃ x y, Inv L x ∧ Inv L₁ y ∧ B.VanishesOutsideSlots (orb L h) y ∧ ∃ d ∈ B.dirs L (χ * ω) {σ a}, mix (F L₁ (ν * ω)) x d y ≠ 0)
    (hx : x ∈ pts B L) (φ : m → B.X → k) (e : m → B.Pt) (hφ : ∀ i, B.IsRow L χ (σ (s i)) (φ i)) (he : ∀ i, B.IsCol L χ (σ (s i)) (e i)) :
    Lin.IsGaussian s s fun w => F L₁ ν (x + lc (φ · • e ·) w) := by
  classical
  obtain ⟨m₁, m₂⟩ := le_inf_iff.1 eM.ge
  have o := fun b => orb_eq_of_nonSplit (ns b) le_rfl (m₁.trans le₁)
  have o₁ := fun b => orb_eq_of_nonSplit (ns b) m₁ le₁
  have o₂ := fun b => orb_eq_of_nonSplit (ns b) m₂ le₂
  obtain ⟨I, _, ω, i₀, one, cd, ch, li, sq⟩ := chars k le₁ le₂ (ab.trans m₂) sup odd
  rw [eM] at li
  have rM : Reach L M := .single ⟨m₁.trans le₁, ab⟩
  have r₁ : Reach L L₁ := .single ⟨le₁, ab.trans m₁⟩
  have νM : CharOf N M ν := ⟨fun a p b q => hν.1 a (m₁ p) b (m₁ q), hν.2⟩
  have νω : ∀ i, CharOf N L₁ (ν * ω i) := fun i =>
    ⟨fun a p b q => by simp [hν.1 a p b q, (li.char i).1 a p b q, mul_mul_mul_comm], fun g h => by simp [hν.2 g h, (li.char i).2 g (hN h)]⟩
  have fM := t.isForm M ν hN rM νM
  have f₁ := fun i => t.isForm L₁ _ (hN.trans m₁) r₁ (νω i)
  have cL := fun i => (t.isForm L (ω i) t.galois.1 .refl ⟨(ch i).1, fun g h => (li.char i).2 g (hN h)⟩).isChar
  let U := org L L₁ (orb L h)
  let W := org L₂ M (orb L h)
  have UW : U ≤ W := sup_le_sup (anti le₂) (inf_le_inf_right _ (anti m₁))
  have WM : W ≤ pts B M := org_le_pts m₂
  have LU : pts B L ≤ U := le_sup_left
  have p₁ : ∀ i, PolyOn U 0 (F L₁ (ν * ω i)) := fun i => (f₁ i).polyOn (pts B _).zero_mem (org_le_pts le₁)
  let D (i) := B.dirs L₁ (χ * (ν * ω i)) .univ
  have dD : ∀ i a {φ e}, B.IsRow L (χ * ω i) (σ a) φ → B.IsCol L (χ * ω i) (σ a) e → φ • e ∈ D i := fun i a _ _ p q => by
    obtain ⟨c, e, u, v⟩ := same le₁ (o₁ (σ a)) (cL i) (f₁ i).isChar fun l h e => by simp [triv a l h e]
    exact Submodule.subset_span ⟨_, trivial, _, _, u _ p, v _ q, (e _ _).symm⟩
  have fac : ∀ i, ∀ x ∈ U, F M ν x ≠ 0 → ∃ K, ∀ d ∈ D i, F L₁ (ν * ω i) (x + d) = K * F M ν (x + d) := fun i x hx n => by
    replace hx := org_le_pts le₁ hx
    obtain ⟨c, ar⟩ := t.artin L₁ M ν hN r₁ hν I ω li
    refine ⟨F L₁ (ν * ω i) x / F M ν x, fun d hd => ?_⟩
    have hy := add_mem hx (dirs_le_pts hd)
    have : ∀ j ∈ ({i}ᶜ : Finset I), F L₁ (ν * ω j) (x + d) = F L₁ (ν * ω j) x := fun j n => (f₁ j).null _ _ hy hx fun r => by
      rw [Pi.add_apply, add_sub_cancel_left]
      refine mem_null_of_mem_dirs_of_not_sameAt (f₁ j).isChar (f₁ i).isChar (fun b _ e => absurd (li.inj j i fun g hg => ?_) (by simpa using n)) hd r
      obtain ⟨l, hl, q⟩ := ns b g (le₁ hg)
      simpa [fun i => (li.char i).1 _ (m₁ (inv_mem hl)) g hg, fun i => (li.char i).2 _ (inv_mem hl)] using
        e _ (mul_mem (m₁ (inv_mem hl)) hg) (by rw [mul_smul, ← q, inv_smul_smul])
    rw [div_mul_eq_mul_div, eq_div_iff n, ar _ hx, ar _ hy]
    simp only [Fintype.prod_eq_mul_prod_compl i]; rw [Finset.prod_congr rfl this]; ring
  have sp : ∀ i a, ∃ φ e α β, B.IsRow L (χ * ω i) (σ a) φ ∧ B.IsCol L (χ * ω i) (σ a) e ∧ B.IsRow L₁ (χ * (ν * ω i)) h α ∧
      B.IsCol L₁ (χ * (ν * ω i)) h β ∧ ∃ x ∈ U, mix (F L₁ (ν * ω i)) x (φ • e) (α • β) ≠ 0 := fun i a => by
    obtain ⟨x, y, hx, hy, on, d, hd, n⟩ := c a _ (ch i)
    obtain ⟨y', hy', q⟩ := exists_mem_dirs_mix_eq (b := h) (f₁ i) (anti le₁ hx) (anti le₁ (dirs_le_pts hd)) hy (by rwa [o₁])
    have ne := (t.ne_zero L₁ _ (hN.trans m₁) r₁ (νω i)).imp fun x => And.imp_left (@LU x)
    by_contra! z
    exact n (q.trans (mix_span (p₁ i) ne (dirs_le_pts.trans LU) hd (dirs_le_org_of_orb_eq (o₁ h) hy') (fun φ e p q =>
      mix_span (p₁ i) ne (dirs_le_org_of_orb_eq (o₁ h)) hy' (LU (dirs_le_pts (mem p q))) fun α β => z φ e α β p q) x (LU hx)))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (big.trans cd.ge)
  choose φ₀ e₀ α β hφ₀ he₀ hα hβ ex using fun i => sp (j i) (s i)
  obtain ⟨x₀, hx₀, n⟩ := PolyOn.exists_ne (U := U) (x := 0) (u := Option.elim' (F M ν) fun i x => mix (F L₁ (ν * ω (j i))) x (φ₀ i • e₀ i) (α i • β i))
    (Option.forall.2 ⟨fM.polyOn (pts B _).zero_mem (UW.trans WM), fun i =>
      poly_mix (p₁ _) (LU (dirs_le_pts (mem (hφ₀ i) (he₀ i)))) (dirs_le_org_of_orb_eq (o₁ h) (mem (hα i) (hβ i)))⟩)
    (by simp only [zero_add]; exact Option.forall.2 ⟨(t.ne_zero M ν hN rM νM).imp fun x => And.imp_left (@LU x), ex⟩)
  simp only [zero_add, Option.forall, Option.elim'] at n
  have hv := sub_mem (LU hx) hx₀
  have xt := fun t : k => add_mem hx₀ (U.smul_mem t hv)
  suffices G : ∀ x ∈ U, Lin.IsGaussian s s fun w => F M ν (x + lc (φ · • e ·) w) by
    have ld : ∀ w : Matrix m m k, Lin.Blk s s w → lc (φ · • e ·) w ∈ D i₀ := fun w => lc_mem fun a b q =>
      dD i₀ (s a) (by simpa [one] using hφ a) (by simpa [one, q] using he b)
    suffices ∀ t : k, Lin.IsGaussian s s fun w => F L₁ (ν * ω i₀) (x₀ + t • (x - x₀) + lc (φ · • e ·) w) by simpa [one] using this 1
    obtain ⟨P, hP⟩ := curve fM (WM (UW hx₀)) (WM (UW hv)) (zero_mem _) (c := fun t => x₀ + t • (x - x₀)) (by simp)
    refine closed (fun w b => curve (f₁ _) (add_mem (org_le_pts le₁ hx₀) (dirs_le_pts (ld w b))) (org_le_pts le₁ hv) (zero_mem _) fun t => by module)
      ((gen hP (t := 0) (by simpa using n.1)).mono fun t n => ?_)
    obtain ⟨K, hK⟩ := fac i₀ _ (xt t) n
    obtain ⟨c, A, C, q⟩ := G _ (xt t)
    exact ⟨K * c, A, C, fun w b => by rw [mul_assoc, ← q w b]; exact hK _ (ld w b)⟩
  intro x hx
  have u₂ := fun i b => up (χ := χ * ω i) (ψ := χ) le₂ (o₂ b) (by simpa using (ch i).2)
  have u₁ := fun i => up (χ := χ * (ν * ω i)) (ψ := χ * ν) m₁ ((o h).trans (o₁ h).symm) (by simpa using (li.char i).2)
  have α' := fun i => (u₁ _).1 _ (hα i)
  have β' := fun i => (u₁ _).2 _ (hβ i)
  choose κ k0 k1 k2 using fun a => same (χ := χ) m₂ ((o (σ a)).trans (o₂ _).symm) (fun a p b q => by simpa [one] using cL i₀ a (le₂ p) b (le₂ q)) fM.isChar
    fun l h e => by simp [triv a l (m₁ h) e]
  have φt : ∀ (t : k) i, B.IsRow L₂ χ (σ (s i)) (φ₀ i + t • (φ i - φ₀ i)) := fun t i =>
    have a := (u₂ _ _).1 _ (hφ₀ i)
    have b := (up le₂ (o₂ _) fun _ _ => rfl).1 _ (hφ i)
    ⟨fun l h r => by simp [a.eig l h r, b.eig l h r]; ring, fun r h => by simp [a.on r h, b.on r h]⟩
  have et : ∀ (t : k) i, B.IsCol L₂ χ (σ (s i)) (e₀ i + t • (e i - e₀ i)) := fun t i =>
    have a := (u₂ _ _).2 _ (he₀ i)
    have b := (up le₂ (o₂ _) fun _ _ => rfl).2 _ (he i)
    ⟨add_mem a.mem (B.cols.smul_mem _ (sub_mem b.mem a.mem)), fun l h r => by simp [a.eig l h r, b.eig l h r]; module, fun r h => by simp [a.on r h, b.on r h]⟩
  let d (t : k) (a b : m) := (φ₀ a + t • (φ a - φ₀ a)) • (e₀ b + t • (e b - e₀ b))
  have dW : ∀ t (w : Matrix m m k), Lin.Blk s s w → lc (d t) w ∈ W := fun t w => lc_mem fun a b q =>
    Submodule.mem_sup_left (dirs_le_pts (mem (φt t a) (q ▸ et t b)))
  have uM : ∀ v : Matrix m m k, lc (α · • β ·) v ∈ pts B M := fun v =>
    sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _ (dirs_le_pts (mem (α' a) (β' b)))
  have zero : ∀ a b p q, s a = s b → mix (F M ν) x₀ (φ₀ a • e₀ b) (α p • β q) ≠ 0 →
      ∀ g ∈ L₁, (ω (j a) g * ω (j p) g : k) = ω (j b) g * ω (j q) g := fun a b p q sab n g hg => by
    have cj := t.conj M ν hN rM νM g⁻¹ (le₁ (inv_mem hg)) fun l hl =>
      ⟨(M.mul_mem_cancel_right (inv_mem hl)).1 (ab (Subgroup.commutator_mem_commutator (le₁ (inv_mem hg)) (le₁ (m₁ hl)))), by
        have := mul_mem (inv_mem hg) (m₁ hl)
        rw [inv_inv, hν.1 _ this _ hg, mul_comm, ← hν.1 _ hg _ this, mul_inv_cancel_left]⟩
    have := mix_weight fM cj (WM (UW hx₀)) (funext (org_le_pts le₁ hx₀ _ (inv_mem (inv_mem hg))))
      (k1 _ _ ((u₂ _ _).1 _ (hφ₀ a))) (k2 (s a) (e₀ b) (sab ▸ (u₂ _ _).2 _ (he₀ b))) (α' p) (β' q)
    rw [k0] at this
    replace this := this n _ _ (weight (hφ₀ a) (he₀ b) (le₁ hg)) (weight (hα p) (hβ q) hg)
    simp only [Pi.mul_apply, Units.val_mul, mul_div_mul_left _ _ (Units.ne_zero _)] at this
    exact (eq_of_div_eq_one ((mul_div_mul_comm ..).trans this)).symm
  suffices ∀ t : k, Lin.IsGaussian s s fun w => F M ν (x₀ + t • (x - x₀) + lc (d t) w) by simpa only [d, one_smul, add_sub_cancel] using this 1
  replace hv := sub_mem hx hx₀
  replace xt := fun t : k => UW (add_mem hx₀ (U.smul_mem t hv))
  refine line (u := (α · • β ·)) (fun t => ⟨fun v => ?_, fun w b n => ?_⟩) (fun v w b => ?_) (by simpa using n.1) (fun i z => n.2 i ?_)
    (fun i a b q => by_contra fun n => q (j.injective (li.inj _ _ fun g hg => ?_))) fun a b q e => by_contra fun n => q (j.injective (sq _ _ ?_))
  · obtain ⟨G, hG, q⟩ := Coords.isForm ⟨σ, s, s, _, _, fun i => k1 _ _ (φt t i), fun i => k2 _ _ (et t i)⟩ fM (add_mem (WM (xt t)) (uM v))
    refine ⟨G, hG, fun w bl => Eq.trans (congrArg _ (congrArg _ (Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_))) (q w bl)⟩
    by_cases e : s a = s b
    · simp only [e, k0, d]
    · simp only [bl a b e, zero_smul]
  · have hy := add_mem (xt t) (dW t w b)
    obtain ⟨G, hG⟩ := fM.lifts_of_pure (WM hy) n fun d hd => pure _ (add_mem hy (dirs_le_org_of_orb_eq (o h) hd))
    let A : Coords B M (χ * ν) Unit m m := ⟨fun _ => h, 0, 0, α, β, α', β'⟩
    exact ⟨A.mat G, fun v => A.lifts (T := {h}) (fun _ => rfl) hG fun _ _ n => (n rfl).elim⟩
  · have q := fun t => WM (dW t w b)
    refine curve fM (add_mem (add_mem (WM (UW hx₀)) (q 0)) (uM v)) (add_mem (WM (UW hv)) ((pts B M).smul_mem 2⁻¹ (sub_mem (q 1) (q (-1)))))
      (sub_mem ((pts B M).smul_mem 2⁻¹ (add_mem (q 1) (q (-1)))) (q 0)) fun t => ?_
    suffices lc (d t) w = (1 - t ^ 2) • lc (d 0) w + ((t ^ 2 + t) / 2) • lc (d 1) w + ((t ^ 2 - t) / 2) • lc (d (-1)) w by rw [this]; module
    simp only [lc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => funext fun r => ?_
    simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply', smul_eq_mul]; module
  · obtain ⟨K, hK⟩ := fac (j i) _ hx₀ n.1
    have a := dD _ _ (hφ₀ i) (he₀ i)
    have b : α i • β i ∈ D (j i) := Submodule.subset_span ⟨_, trivial, _, _, hα i, hβ i, rfl⟩
    have c := hK 0 (zero_mem _)
    simp only [d, zero_smul, add_zero, zero_add, mix, add_assoc] at z c ⊢
    rw [c, hK _ a, hK _ b, hK _ (add_mem a b)]; linear_combination K ^ 2 * z
  · exact Units.ext (mul_left_cancel₀ (Units.ne_zero _) (zero i i a b rfl (by simpa [d] using n) g hg))
  · simpa only [pow_two] using zero a b a b e (by simpa [d] using n)

end ArtinSoluble.L.Purity₂.Glue
