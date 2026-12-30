import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Gluing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
namespace ArtinSoluble.L.Purity₂.Gen
open PreBlocks MvPolynomial
variable {k Γ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {B : Blocks k Γ} {N L : Subgroup Γ} {χ ψ ν : Γ → kˣ} {h b : B.S}
  {f : B.Pt → k} {x y d e e' : B.Pt} {φ φ' : B.X → k} {T : Set B.S}

variable (L) in
def Mixed (b h : B.S) (χ : Γ → kˣ) (f : B.Pt → k) : Prop :=
  ∃ x y φ e, Inv L x ∧ Inv L y ∧ B.VanishesOutsideSlots (orb L h) y ∧ B.IsRow L χ b φ ∧ B.IsCol L χ b e ∧ mix f x (φ • e) y ≠ 0

variable (L) in
def Impure (b : B.S) (χ : Γ → kˣ) (f : B.Pt → k) : Prop :=
  ∃ x φ φ' e e', Inv L x ∧ B.IsRow L χ b φ ∧ B.IsRow L χ b φ' ∧ B.IsCol L χ b e ∧ B.IsCol L χ b e' ∧ defect f x φ φ' e e' ≠ 0

theorem mixed (hf : B.IsForm L χ f) : B.Coupled L f b h → Mixed L b h χ f := fun ⟨_, _, _, hx, hy, hz, a, b, n⟩ =>
  let ⟨_, hd, _, _, _, _, p, q, p', q', n⟩ := hf.exists_rankOne hx hy hz a b n
  ⟨_, _, _, _, hx.add (dirs_le_pts hd), p'.inv_smul q', q'.on.smul_left _, p, q, n⟩

theorem Mixed.coupled : Mixed L b h χ f → B.Coupled L f b h := fun ⟨_, _, _, _, hx, hy, o, p, q, n⟩ =>
  ⟨_, _, _, hx, p.inv_smul q, hy, q.on.smul_left _, o, n⟩

theorem Mixed.congr (m : Mixed L b h χ f) (e : ∀ g ∈ L, χ g = ψ g) : Mixed L b h ψ f := let ⟨_, _, _, _, hx, hy, o, p, q, n⟩ := m
  ⟨_, _, _, _, hx, hy, o, (Glue.up le_rfl rfl e).1 _ p, (Glue.up le_rfl rfl e).2 _ q, n⟩

variable (N L ν) in
structure PolynomialWitness (A : (Γ → kˣ) → (B.Pt → k) → Prop) : Prop where
  le : N ≤ L
  smul : ∀ χ f g (c : k), c ≠ 0 → (∀ x, Inv N x → g x = c * f x) → A χ f → A χ g
  wit : ∀ χ f, IsChar L χ → B.IsForm N (χ * ν) f → A χ f → ∃ P : MvPolynomial (pts B N) k, P.eval (f ·.1) ≠ 0 ∧
    ∀ ψ (Φ : B.Deform L ψ) g, P.eval (fun x => g (Φ.pt x)) ≠ 0 → A (χ * ψ) g

section
variable (Φ : B.Deform L ψ)
theorem deform_pt_add (x y) : Φ.pt (x + y) = Φ.pt x + Φ.pt y := funext fun r => (Φ.loc r).map_add _ _
theorem deform_pt_smul : (φ / Φ.u) • Φ.u • Φ.pt e = Φ.pt (φ • e) := by ext; simp [Deform.pt, smul_smul, Φ.u_ne]
theorem dinv (h : Inv L x) : Inv L (Φ.pt x) := fun l m r => by simp only [Deform.pt, h l m r, Φ.inv l m r]
theorem vanishesOutside_pt (h : B.VanishesOutsideSlots T x) : B.VanishesOutsideSlots T (Φ.pt x) := fun r n => by simp [Deform.pt, h r n]

theorem deform_isRow (h : B.IsRow L χ b φ) : B.IsRow L (χ * ψ) b (φ / Φ.u) :=
  ⟨fun l m r => by simp [h.eig l m r, Φ.u_eig l m r]; ring, fun r n => by simp [h.on r n]⟩

theorem deform_isCol (h : B.IsCol L χ b e) : B.IsCol L (χ * ψ) b (Φ.u • Φ.pt e) :=
  ⟨Φ.mem e h.mem, fun l m r => by simp [Deform.pt, h.eig l m r, Φ.u_eig l m r, Φ.inv l m r]; module, (vanishesOutside_pt Φ h.on).smul_left _⟩
end

theorem polynomialWitness_mixed (le : N ≤ L) : PolynomialWitness N L ν (Mixed L b h) := by
  refine ⟨le, fun χ f g c c0 z ⟨x, y, φ, e, hx, hy, o, p, q, n⟩ => ⟨x, y, φ, e, hx, hy, o, p, q, ?_⟩, fun χ f _ _ ⟨x, y, φ, e, hx, hy, o, p, q, n⟩ => ?_⟩ <;>
    have a := hx.add (p.inv_smul q)
  · replace z := fun x (h : Inv L x) => z x (h.mono le)
    exact Eq.trans_ne (by simp only [mix, z _ hx, z _ a, z _ (hx.add hy), z _ (a.add hy)]; ring) (mul_ne_zero (pow_ne_zero 2 c0) n)
  let V {x : B.Pt} (h : Inv L x) : MvPolynomial (pts B N) k := .X ⟨x, h.mono le⟩
  refine ⟨V hx * V (a.add hy) - V a * V (hx.add hy), ?_⟩
  simp only [V, map_sub, map_mul, eval_X]
  exact ⟨n, fun ψ Φ g n => ⟨_, _, _, _, dinv Φ hx, dinv Φ hy, vanishesOutside_pt Φ o, deform_isRow Φ p, deform_isCol Φ q, by simpa only [mix, deform_pt_smul, deform_pt_add] using n⟩⟩

theorem polynomialWitness_impure (le : N ≤ L) : PolynomialWitness N L ν (Impure L b) := by
  refine ⟨le, fun χ f g c c0 z ⟨x, φ, φ', e, e', hx, p, p', q, q', n⟩ => ⟨x, φ, φ', e, e', hx, p, p', q, q', ?_⟩,
    fun χ f _ _ ⟨x, φ, φ', e, e', hx, p, p', q, q', n⟩ => ?_⟩ <;>
    have a : ∀ {φ e}, B.IsRow L χ b φ → B.IsCol L χ b e → Inv L (x + φ • e) := fun p q => hx.add (p.inv_smul q)
  · replace z := fun x (h : Inv L x) => z x (h.mono le)
    exact Eq.trans_ne (by simp only [defect, mix, z _ hx, z _ (a p q), z _ (a p' q), z _ (a p q'), z _ (a p' q'), z _ ((a p q).add (p'.inv_smul q'))]; ring)
      (mul_ne_zero (pow_ne_zero 2 c0) n)
  let V {x : B.Pt} (h : Inv L x) : MvPolynomial (pts B N) k := .X ⟨x, h.mono le⟩
  refine ⟨V hx * V ((a p q).add (p'.inv_smul q')) - V (a p q) * V (a p' q') + (V (a p q') - V hx) * (V (a p' q) - V hx), ?_⟩
  simp only [V, map_sub, map_mul, map_add, eval_X]
  exact ⟨n, fun ψ Φ g n => ⟨_, _, _, _, _, dinv Φ hx, deform_isRow Φ p, deform_isRow Φ p', deform_isCol Φ q, deform_isCol Φ q', by simpa only [defect, mix, deform_pt_smul, deform_pt_add] using n⟩⟩

theorem polynomialWitness_not_gaussian : PolynomialWitness L L 1 fun χ f => ¬ B.Gaussian L χ T f := by
  refine ⟨le_rfl, fun χ f g c c0 z => mt fun h x hx n => (h x hx (z x hx ▸ mul_ne_zero c0 n)).imp fun G h m s φ e a => mul_left_cancel₀ c0 ?_,
    fun χ f _ hf n => ?_⟩
  · rw [← z _ (hx.add (.sum fun i _ => (a i).2.1.inv_smul (a i).2.2)), h m s φ e a, z x hx, mul_assoc]
  rw [mul_one] at hf
  unfold Gaussian at n; push Not at n
  obtain ⟨x, hx, ne, n⟩ := n
  obtain ⟨_, y, P, hy, ne, z⟩ := hf.exists_equation hx ne n
  refine ⟨P.rename fun i => ⟨x + y i, hx.add (dirs_le_pts (hy i))⟩, ?_⟩
  simp only [eval_rename]
  refine ⟨ne, fun ψ Φ g n h => n (z (g ∘ Φ.pt) x fun n => ?_)⟩
  obtain ⟨G, hG⟩ := h _ (dinv Φ hx) n
  refine ⟨fun s => (G s).compl₁₂ (.pi fun r => Φ.u r • Φ.loc r ∘ₗ .proj r) (.mulRight k Φ.u⁻¹), fun m s φ e a => ?_⟩
  have := hG m s _ _ fun i => ⟨(a i).1, deform_isRow Φ (a i).2.1, deform_isCol Φ (a i).2.2⟩
  simp only [deform_pt_smul] at this; simp only [div_eq_mul_inv] at this
  exact (congrArg g (by ext; simp [Deform.pt])).trans this

theorem two {g : B.Pt → k} (a : PolyOn (pts B L) 0 f) (b : PolyOn (pts B L) 0 g) (hx : Inv L x) (hy : Inv L y) (n : f x ≠ 0) (m : g y ≠ 0) :
    ∃ x, Inv L x ∧ f x ≠ 0 ∧ g x ≠ 0 :=
  let ⟨x, h, n⟩ := PolyOn.exists_ne (u := ![f, g]) (Fin.forall_fin_two.2 ⟨a, b⟩) (Fin.forall_fin_two.2 ⟨⟨x, hx, by simpa⟩, y, hy, by simpa⟩)
  ⟨x, h, by simpa using n⟩

theorem poly (hf : B.IsForm N χ f) (le : N ≤ L) : PolyOn (pts B L) 0 f := hf.polyOn .zero (Glue.anti le)

theorem poly_defect (h : PolyOn (pts B L) 0 f) (p : B.IsRow L χ b φ) (p' : B.IsRow L χ b φ') (q : B.IsCol L χ b e) (q' : B.IsCol L χ b e') :
    PolyOn (pts B L) 0 (defect f · φ φ' e e') := fun a ha v hv => by
  choose P hP using fun a ha => h a ha v hv
  obtain ⟨Q, hQ⟩ := Glue.poly_mix h (p.inv_smul q) (p'.inv_smul q') a ha v hv
  exact ⟨Q + (P _ (add_mem ha (dirs_le_pts (Glue.mem p q'))) - P _ ha) * (P _ (add_mem ha (dirs_le_pts (Glue.mem p' q))) - P _ ha), fun t => by
    simp [← hP, ← hQ, defect, add_right_comm _ (t • v)]⟩

theorem above {F} (t : B.Tower N L χ F) (ab : ⁅L, L⁆ ≤ N) (ns : ∀ s : B.S, NonSplit N L s) :
    (Mixed L b h χ (F L 1) → Mixed L b h χ (F N 1)) ∧ (Impure L b χ (F L 1) → Impure L b χ (F N 1)) := by
  classical
  have le := t.galois.1
  have fN := t.isForm N 1 le_rfl t.reach .one
  have fL := t.isForm L 1 le .refl .one
  rw [mul_one] at fL
  have := fN.finite
  obtain ⟨I, _, ω, li, out, sur⟩ := WreathDefect.exists_lists le ab (1 : Γ → kˣ)
  obtain ⟨i, one⟩ : ∃ i, ω i = 1 := (sur 1 .one).imp fun i h => funext fun g => (em _).elim (h g) (out i g)
  have f₁ := fun j => t.isForm L _ le .refl (li.char j)
  obtain ⟨c, ar⟩ := t.artin L N 1 le_rfl .refl .one I ω li
  have fac : ∀ {g x}, PolyOn (pts B L) 0 g → Inv L x → g x ≠ 0 → ∃ x K, Inv L x ∧ g x ≠ 0 ∧ F L 1 x = K * F N 1 x ∧
      ∀ d ∈ B.dirs L χ .univ, F L 1 (x + d) = K * F N 1 (x + d) := fun p hx n => by
    obtain ⟨y, hy, m⟩ := t.ne_zero N 1 le_rfl t.reach .one
    obtain ⟨x, hx, m, n⟩ := two p (poly fN le) hx hy n m
    refine ⟨x, _, hx, m, (div_mul_cancel₀ _ n).symm, fun d hd => ?_⟩
    have hy := hx.add (dirs_le_pts hd)
    have : ∀ j ∈ ({i}ᶜ : Finset I), F L (ω j) (x + d) = F L (ω j) x := fun j n => (f₁ j).null _ _ hy hx fun r => by
      rw [Pi.add_apply, add_sub_cancel_left]
      refine mem_null_of_mem_dirs_of_not_sameAt (f₁ j).isChar fL.isChar (fun b _ e => absurd (li.inj j i fun g hg => ?_) (by simpa using n)) hd r
      obtain ⟨l, hl, q⟩ := ns b g hg
      simpa [(li.char j).1 _ (le (inv_mem hl)) g hg, (li.char j).2 _ (inv_mem hl), one] using
        e _ (mul_mem (le (inv_mem hl)) hg) (by rw [mul_smul, ← q, inv_smul_smul])
    rw [div_mul_eq_mul_div, eq_div_iff n, ar _ hx, ar _ hy]
    simp only [Fintype.prod_eq_mul_prod_compl i, one_mul, one]; rw [Finset.prod_congr rfl this]; ring
  have m : ∀ {b φ e}, B.IsRow L χ b φ → B.IsCol L χ b e → φ • e ∈ B.dirs L χ .univ := fun p q => p.smul_mem_directions_of_mem q trivial
  refine ⟨fun c => ?_, fun ⟨x, φ, φ', e, e', hx, p, p', q, q', n⟩ => ?_⟩
  · obtain ⟨_, _, _, hx, hy, hz, a, b, n⟩ := c.coupled
    obtain ⟨_, hd, _, _, _, _, p, q, p', q', n⟩ := fL.exists_rankOne hx hy hz a b n
    obtain ⟨x, K, hx, n, z, s⟩ := fac (Glue.poly_mix (poly fL le_rfl) (p.inv_smul q) (p'.inv_smul q')) (hx.add (dirs_le_pts hd)) n
    refine ⟨_, _, _, _, hx, p'.inv_smul q', q'.on.smul_left _, p, q, right_ne_zero_of_mul (a := K ^ 2) (Eq.trans_ne ?_ n)⟩
    simp only [mix, add_assoc, z, s _ (m p q), s _ (m p' q'), s _ (add_mem (m p q) (m p' q'))]; ring
  · obtain ⟨x, K, hx, n, z, s⟩ := fac (poly_defect (poly fL le_rfl) p p' q q') hx n
    refine ⟨_, _, _, _, _, hx, p, p', q, q', right_ne_zero_of_mul (a := K ^ 2) (Eq.trans_ne ?_ n)⟩
    simp only [defect, mix, add_assoc, z, s _ (m p q), s _ (m p' q), s _ (m p q'), s _ (m p' q'), s _ (add_mem (m p q) (m p' q'))]; ring

theorem cut (hT : ∀ l ∈ L, ∀ s, l • s ∈ T ↔ s ∈ T) (hx : Inv L x) : ∃ y z, Inv L y ∧ Inv L z ∧ B.VanishesOutsideSlots Tᶜ y ∧ B.VanishesOutsideSlots T z ∧ y + z = x := by
  classical
  have : Inv L fun r => if B.slot r ∈ T then x r else 0 := fun l m r => by simp only [B.slot_smul, hT l m, hx l m r]
  exact ⟨_, _, hx.sub this, this, by simp +contextual [VanishesOutsideSlots], fun _ n => if_neg n, sub_add_cancel ..⟩

theorem mix_slots [L.FiniteIndex] (p : PolyOn (pts B L) 0 f) (hd : Inv L d) (hy : Inv L y) (on : B.VanishesOutsideSlots T y)
    (z : ∀ h ∈ T, ∀ y, Inv L y → B.VanishesOutsideSlots (orb L h) y → ∀ x, Inv L x → mix f x d y = 0) : ∀ x, Inv L x → mix f x d y = 0 := by
  by_cases! ne : ∀ x, Inv L x → f x = 0
  · exact fun x hx => by simp [mix, ne _ hx, ne _ (hx.add hd)]
  obtain ⟨x₀, h₀, ne⟩ := ne
  obtain ⟨_, v, m, -, sur⟩ := B.exists_slot_reps L T
  obtain ⟨s, o⟩ : ∃ s : Finset _, B.VanishesOutsideSlots {t | ∃ i ∈ s, t ∈ orb L (v i)} y := ⟨.univ, on.mono fun t h => by simpa using sur t h⟩
  clear on
  induction s using Finset.induction generalizing y with
  | empty => simp [show y = 0 from funext fun r => o r (by simp), mix, mul_comm]
  | insert i s _ ih =>
    obtain ⟨a, c, ha, hc, oa, oc, rfl⟩ := cut (T := orb L (v i)) (fun _ m _ => smul_mem_orb m) hy
    by_contra! ⟨x, hx, n⟩
    obtain ⟨x, hx, n⟩ := two (g := fun x => f (x + a)) (Glue.poly_mix p hd hy)
      (fun u hu w hw => by simpa [add_right_comm u a] using p _ (Inv.add hu ha) w hw) hx (h₀.sub ha) n (by simpa)
    have e1 := ih ha (fun r n => (em _).elim (fun k => by simpa [oc r k] using o r (by simpa using And.intro k n)) (oa r)) x hx
    have e2 := z _ (m i) c hc oc _ (hx.add ha)
    refine mul_ne_zero n.1 n.2 ?_
    simp only [mix, ← add_assoc, add_right_comm x a d] at e1 e2 ⊢
    linear_combination f (x + a + c) * e1 + f x * e2

theorem encode [L.FiniteIndex] (hχ : IsChar L χ) (hT : ∀ l ∈ L, ∀ s, l • s ∈ T ↔ s ∈ T) (hh : h ∈ T) (hb : b ∉ T) (pf : PolyOn (pts B L) 0 f)
    (m : Mixed L b h χ f) (i : Impure L b χ f) : ∃ (x : Fin 7 → B.Pt) (P : MvPolynomial (Bool × Fin 7) k), (∀ i, Inv L (x i) ∧ B.VanishesOutsideSlots Tᶜ (x i)) ∧
      (∃ y : Bool → B.Pt, (∀ t, Inv L (y t) ∧ B.VanishesOutsideSlots T (y t)) ∧ P.eval (fun a => f (x a.2 + y a.1)) ≠ 0) ∧
      ∀ g ψ (y : Bool → B.Pt), PolyOn (pts B L) 0 g → IsChar L ψ → SameAt L b χ ψ → (∀ t, Inv L (y t) ∧ B.VanishesOutsideSlots T (y t)) →
        P.eval (fun a => g (x a.2 + y a.1)) ≠ 0 → Impure L b ψ g ∧ ∃ h ∈ T, Mixed L b h ψ g := by
  obtain ⟨_, y, α, β, h1, hy, oy, a, c, m⟩ := m
  obtain ⟨_, φ, φ', e, e', h2, p, p', q, q', n⟩ := i
  obtain ⟨x, hx, n⟩ := two (poly_defect pf p p' q q') (Glue.poly_mix pf (a.inv_smul c) hy) h2 h1 n m
  obtain ⟨x, z, ix, iz, ox, oz, rfl⟩ := cut hT hx
  let D : Fin 7 → B.Pt := ![0, φ • e + φ' • e', φ • e, φ' • e', φ • e', φ' • e, α • β]
  have hD : ∀ i, D i ∈ B.dirs L χ {b} := fun i => by
    fin_cases i
    exacts [zero_mem _, add_mem (Glue.mem p q) (Glue.mem p' q'), Glue.mem p q, Glue.mem p' q', Glue.mem p q', Glue.mem p' q, Glue.mem a c]
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Bool × Fin 7) k, ∀ g (y : Bool → B.Pt), P.eval (fun a => g (x + D a.2 + y a.1)) =
      defect g (x + y false) φ φ' e e' * mix g (x + y false) (α • β) (y true - y false) := by
    let V (i) : MvPolynomial (Bool × Fin 7) k := .X (false, i)
    refine ⟨(V 0 * V 1 - V 2 * V 3 + (V 4 - V 0) * (V 5 - V 0)) * (V 0 * .X (true, 6) - V 6 * .X (true, 0)), fun g y => ?_⟩
    simp only [defect, mix, add_right_comm _ (y false) (_ • _), add_add_sub_cancel]
    simp [V, D, add_assoc]
  refine ⟨(x + D ·), P, fun i => ⟨ix.add (dirs_le_pts (hD i)), ox.add ((on_orb_of_mem_dirs (hD i)).mono fun _ ⟨l, m, e⟩ => e ▸ mt (hT l m b).1 hb)⟩,
    ⟨(cond · (z + y) z), Bool.forall_bool.2 ⟨⟨iz, oz⟩, iz.add hy, oz.add (oy.mono fun _ ⟨l, m, e⟩ => e ▸ (hT l m h).2 hh)⟩,
      (hP f (cond · (z + y) z)).trans_ne (by simpa using n)⟩, fun g ψ y pg hψ s hy n => ?_⟩
  rw [hP, mul_ne_zero_iff] at n
  obtain ⟨κ, k0, k1, k2⟩ := Glue.same le_rfl rfl hχ hψ s
  have hx := ix.add (hy false).1
  refine ⟨⟨_, _, _, _, _, hx, k1 _ p, k1 _ p', k2 _ q, k2 _ q', by simpa only [defect, k0] using n.1⟩, by_contra fun no => n.2 ?_⟩
  exact mix_slots (T := T) pg (a.inv_smul c) ((hy _).1.sub (hy _).1) (fun r n => by simp [(hy _).2 r n])
    (fun h m y hy o x hx => by_contra fun n => no ⟨h, m, _, _, _, _, hx, hy, o, k1 _ a, k2 _ c, by rwa [k0]⟩) _ hx

end ArtinSoluble.L.Purity₂.Gen
