import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Gluing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors

set_option linter.unusedSectionVars false

namespace ArtinSoluble.R.Bundle
open IsLocalRing

variable {O O₀ : Type} [CommRing O] [CommRing O₀] {P G I ι : Type} [Group G] {p : ℕ} [Fact p.Prime]

theorem nakayama [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O) {M : Type} [AddCommGroup M] [Module O M]
    [Module.Finite O M] (ρ : Representation O G M) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hNp : ∀ g : G, ∃ n, g ^ p ^ n ∈ N) (hN : ∀ n ∈ N, ∀ x, ρ n x = x) (S : Submodule O M)
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (H : ∀ S', S ≤ S' → (∀ g x, x - ρ g x ∈ S') → S' = ⊤) : S = ⊤ := by
  refine (eq_top_or_exists_le_coatom S).resolve_right fun ⟨C, hC, hle⟩ => ?_
  have := isSimpleModule_iff_isCoatom.2 hC
  have hk : ∀ x : M ⧸ C, p • x = 0 := fun x => by
    rw [← eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := O) (M := M ⧸ C))] at hp
    rw [← Nat.cast_smul_eq_nsmul O]; exact Module.mem_annihilator.1 hp x
  let : Module (ZMod p) (M →ₗ[O] M ⧸ C) := AddCommGroup.zmodModule fun φ => LinearMap.ext fun x => hk _
  let T : AddSubgroup (M →ₗ[O] M ⧸ C) :=
    { carrier := {φ | ∀ x ∈ S, φ x = 0}
      zero_mem' := by simp
      add_mem' := fun a b x hx => by simp [a x hx, b x hx]
      neg_mem' := fun a x hx => by simp [a x hx] }
  obtain ⟨φ, h1, h2, h3⟩ := Local.exists_fixed (Local.toZModRepresentation p (ρ.linHom (.trivial O G (M ⧸ C)))) N hNp
    (AddSubgroup.toZModSubmodule p T) (fun g φ h x hx => h _ (hS g⁻¹ x hx)) (w := C.mkQ)
    (fun x hx => (Submodule.Quotient.mk_eq_zero C).2 (hle hx))
    (fun h => hC.1 (by simpa using congrArg LinearMap.ker h))
    fun n hn => LinearMap.ext fun x => congrArg C.mkQ (hN _ (inv_mem hn) x)
  refine h2 (LinearMap.ker_eq_top.1 (H _ (fun x hx => h1 x hx) fun g x => ?_))
  have : φ (ρ g⁻¹⁻¹ x) = φ x := LinearMap.congr_fun (h3 g⁻¹) x
  rw [inv_inv] at this
  simp [this]

instance {N : Subgroup G} [N.FiniteIndex] {A : Finset I} : Module.Finite O (fn O N A O) := by
  have := Fintype.ofFinite (G ⧸ N)
  refine .of_surjective (Fintype.linearCombination O fun a : A × G ⧸ N => (⟨_, isFn_delta a⟩ : fn O N A O))
    fun v => ⟨fun a => v.1 a.1 a.2.out, Subtype.ext ?_⟩
  conv_rhs => rw [← IsFn.sum_delta (R := O) v.2]
  simp [Fintype.linearCombination_apply, tens_eq_smul]

theorem exists_norm (O : Type) [CommRing O] (B N : Subgroup G) [B.Normal] [N.Normal] [N.FiniteIndex] (h : N ≤ B) :
    ∃ (Υ : Type) (_ : Fintype Υ) (r : Υ → G) (χ : G → O), (∀ b, r b ∈ B) ∧ (∀ g, ∀ n ∈ N, χ (g * n) = χ g) ∧
      (∀ g, ∑ b, χ (r b * g) = 1) ∧ (∀ g, ∑ b, χ ((r b)⁻¹ * g) = 1) ∧
      ∀ (θ : G ⧸ N → O), ∀ c ∈ B, ∑ b, θ (r b * c) = ∑ b, θ (r b) := by
  classical
  let π : G ⧸ N →* G ⧸ B := QuotientGroup.map N B (.id G) h
  have hπ : ∀ g : G, π g = g := fun _ => rfl
  have := Fintype.ofFinite π.ker
  let χ : G ⧸ N → O := fun x => if x = ((π x).out : G ⧸ N) then 1 else 0
  have h1 : ∀ x, ∑ b : π.ker, χ (b * x) = 1 := fun x => by
    rw [Fintype.sum_eq_single ⟨((π x).out : G ⧸ N) * x⁻¹, by simp [hπ]⟩]
    · simp [χ, hπ]
    · intro b hb
      refine if_neg fun e => hb (Subtype.ext (eq_mul_inv_of_mul_eq ?_))
      rwa [map_mul, b.2, one_mul] at e
  refine ⟨π.ker, this, fun b => b.1.out, fun g => χ g, fun b => ?_, fun g n hn => ?_, fun g => ?_, fun g => ?_,
    fun θ c hc => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, ← hπ, QuotientGroup.out_eq']; exact b.2
  · exact congrArg χ (QuotientGroup.mk_mul_of_mem g hn)
  · simpa using h1 g
  · rw [← h1 g]; exact Fintype.sum_equiv (.inv _) _ _ (by simp)
  · exact Fintype.sum_equiv (Equiv.mulRight (⟨c, by simpa [hπ]⟩ : π.ker)) _ _ (by simp)

namespace Family

variable {sub : ι → Subgroup G} [∀ L, (sub L).Normal] [∀ L, (sub L).FiniteIndex]
variable {F F' : Family O₀ P sub} {f : O →+* O₀} {B L : ι} {Q Q' : Finset P} {Z Z₁ Z₂ : P ⊕ P → G → Prop}

theorem push_add (a b : I → G → O) : push f (a + b) = push f a + push f b := by funext i g; simp

variable (F f L Q) in
def intg : Submodule O (P ⊕ P → G → O) where
  carrier := {w | push f w ∈ F.mod L Q}
  zero_mem' := by
    change push f 0 ∈ F.mod L Q
    convert (F.mod L Q).zero_mem; funext i g; simp
  add_mem' {a b} ha hb := by change push f _ ∈ F.mod L Q; rw [push_add]; exact add_mem ha hb
  smul_mem' r a ha := by
    change push f _ ∈ F.mod L Q
    convert (F.mod L Q).smul_mem (f r) ha; funext i g; simp

theorem isFn_of_mem_intg (hf : Function.Injective f) {w} (h : w ∈ F.intg f L Q) : IsFn (sub L) (Q.disjSum Q) w :=
  (F.isFn _ h).of_push f.map_zero hf

theorem sum_surj [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O) (hf : Function.Injective f)
    (hZ : Shape (sub B) Q Z) (hZ₁ : Shape (sub B) Q Z₁) (hZ₂ : Shape (sub B) Q Z₂) (hle : sub L ≤ sub B)
    (hP : ∀ g ∈ sub B, ∃ n, g ^ p ^ n ∈ sub L) (m₁ : F.mod B Q ≤ F.mod L Q) (m₂ : F'.mod B Q ≤ F'.mod L Q)
    (c₁ : F.ChartAt f L Q Q Z₁) (c₂ : F'.ChartAt f L Q Q Z₂)
    (H : fn O (sub B) (Q.disjSum Q) O ≤ reached (F.intg f B Q ⊔ F'.intg f B Q) Z ⊥) :
    fn O (sub L) (Q.disjSum Q) O ≤ reached (F.intg f L Q ⊔ F'.intg f L Q) Z ⊥ := by
  obtain ⟨Υ, _, r, χ, hr, χ0, χ1, χ2, χ3⟩ := exists_norm O _ _ hle
  have hχ : ∀ {v : P ⊕ P → G → O}, IsFn (sub L) (Q.disjSum Q) v → ∀ a,
      IsFn (sub L) (Q.disjSum Q) fun i g => χ (a * g) * v i g := fun h a =>
    ⟨fun i hi g => by simp [h.supp i hi], fun i g n hn => by rw [← mul_assoc, χ0 _ n hn, h.inv i g n hn]⟩
  have nm : ∀ {F : Family O₀ P sub} {Z}, Shape (sub B) Q Z → F.mod B Q ≤ F.mod L Q → F.ChartAt f L Q Q Z →
      ∀ x ∈ F.intg f B Q, ∃ w ∈ F.intg f L Q, ∀ i g, ∑ b, w i (r b * g) = x i g := by
    intro F Z hZ m c x hx
    have hx' := isFn_of_mem_intg hf hx
    obtain ⟨w, w1, w2⟩ := c.surj _ (hχ (hx'.mono hle le_rfl) 1)
    have : ∑ b, act (r b)⁻¹ w ∈ F.intg f L Q := sum_mem fun b _ => F.act_mem _ _ w1
    have e := c.ext this (m hx) fun i g z => congrArg f (by
      have e : ∀ b, x i (r b * g) = x i g := fun b => by simpa using congrFun₂ (hx'.act_eq (inv_mem (hr b))) i g
      simp [w2 _ _ (hZ.inv i g _ (hr _) z), e, ← Finset.sum_mul, χ1])
    exact ⟨w, w1, fun i g => by simpa using hf (congrFun₂ e i g)⟩
  rw [← Submodule.comap_subtype_eq_top]
  refine nakayama hp (((rep O (P ⊕ P) G O).subrepresentation (fn O (sub L) (Q.disjSum Q) O)
    fun g _ h => IsFn.act h g).comp (sub B).subtype) ((sub L).subgroupOf (sub B)) (fun g => hP g g.2)
    (fun n hn x => Subtype.ext (IsFn.act_eq x.2 hn)) _ ?_ fun S hS hA => eq_top_iff.2 ?_
  · rintro g x ⟨t, ht, w, w1, w2⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 w1
    exact ⟨t, ht, act g.1 a + act g.1 b, Submodule.add_mem_sup (F.act_mem _ _ ha) (F'.act_mem _ _ hb),
      fun i h z => w2 i _ (hZ.inv i h _ (inv_mem g.2) z)⟩
  rintro ⟨v, hv⟩ -
  have hN : IsFn (sub B) (Q.disjSum Q) (∑ b, act (r b)⁻¹ v) :=
    IsFn.of_act_eq ((fn O (sub L) _ O).sum_mem fun b _ => IsFn.act hv _) fun c hc => funext₂ fun i g => by
      have := χ3 (fun x => v i (x * (g : G ⧸ sub L)).out) c⁻¹ (inv_mem hc)
      simp only [← QuotientGroup.mk_mul, IsFn.out hv] at this
      simpa [mul_assoc] using this
  obtain ⟨t, rfl, w, w1, w2⟩ := H hN
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 w1
  obtain ⟨a', a1, a2⟩ := nm hZ₁ m₁ c₁ a ha
  obtain ⟨b', b1, b2⟩ := nm hZ₂ m₂ c₂ b hb
  have hd := IsFn.sub hv ((isFn_of_mem_intg hf a1).add (isFn_of_mem_intg hf b1))
  refine (S.sub_mem_iff_left (S.sum_mem (t := .univ) fun c _ =>
    hA ⟨(r c)⁻¹, inv_mem (hr c)⟩ ⟨_, hχ hd (r c)⁻¹⟩)).1 (hS ?_)
  refine ⟨1, rfl, a' + b', Submodule.add_mem_sup a1 b1, fun i g z => ?_⟩
  rw [map_sub, map_sum, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
  change _ = 1 * (v i g - ∑ c, (χ ((r c)⁻¹ * g) * (v - (a' + b')) i g -
    χ ((r c)⁻¹ * ((r c)⁻¹⁻¹ * g)) * (v - (a' + b')) i ((r c)⁻¹⁻¹ * g)))
  have e : a i g + b i g = ∑ c, v i (r c * g) := by simpa using w2 i g z
  simp [← Finset.sum_mul, ← Finset.mul_sum, χ2, Finset.sum_add_distrib, a2, b2, e]

theorem exists_values {N : Subgroup G} {A : Finset I} {κ : Type} (a : κ → I × G) (h1 : ∀ j, (a j).1 ∈ A)
    (h2 : Function.Injective fun j => ((a j).1, ((a j).2 : G ⧸ N))) (c : κ → O) :
    ∃ v : I → G → O, IsFn N A v ∧ ∀ j, v (a j).1 (a j).2 = c j :=
  ⟨fun i g => Function.extend (fun j => ((a j).1, ((a j).2 : G ⧸ N))) c 0 (i, g),
    ⟨fun i hi g => Function.extend_apply' _ _ _ fun ⟨j, e⟩ => hi ((Prod.mk.inj e).1 ▸ h1 j),
      fun i g n hn => by rw [QuotientGroup.mk_mul_of_mem g hn]⟩, fun j => h2.extend_apply _ _ j⟩

def sumChartCoordinates (B : Subgroup G) (Q : Finset P) {κ : Type} (a : κ → (P ⊕ P) × G) (i : P ⊕ P) (g : G) : Prop :=
  (∃ j, (a j).1 = i ∧ ((a j).2 : G ⧸ B) = g) ∨ ∃ q ∉ Q, i = .inl q

theorem chart_sum [IsLocalRing O] [IsDomain O₀] (hp : (p : O) ∈ maximalIdeal O)
    (hf : Function.Injective f) (hZ₁ : Shape (sub B) Q Z₁) (hZ₂ : Shape (sub B) Q Z₂) {ρ : ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] (hκ : (Q.card + ρ) * (sub B).index ≤ Fintype.card κ)
    (a : κ → (P ⊕ P) × G) (x : κ → P ⊕ P → G → O) (hx : ∀ j, x j ∈ F.intg f B Q ⊔ F'.intg f B Q)
    (hxa : ∀ j k, x j (a k).1 (a k).2 = if j = k then 1 else 0) :
    Shape (sub B) Q (sumChartCoordinates (sub B) Q a) ∧ ∀ L Q', Q ⊆ Q' → sub L ≤ sub B → (∀ g ∈ sub B, ∃ n, g ^ p ^ n ∈ sub L) →
      F.mod B Q ≤ F.mod L Q → F'.mod B Q ≤ F'.mod L Q → F.ChartAt f L Q Q Z₁ → F'.ChartAt f L Q Q Z₂ →
      F.ChartAt f L Q Q' Z₁ → F'.ChartAt f L Q Q' Z₂ →
      Module.rank O₀ ((F.sum F').mod L Q') ≤ ((Q'.card + ρ) * (sub L).index : ℕ) →
      (F.sum F').ChartAt f L Q Q' (sumChartCoordinates (sub B) Q a) := by
  classical
  have xf : ∀ j, IsFn (sub B) (Q.disjSum Q) (x j) := fun j => by
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (hx j)
    exact e ▸ (isFn_of_mem_intg hf ha).add (isFn_of_mem_intg hf hb)
  have aQ : ∀ j, (a j).1 ∈ Q.disjSum Q := fun j => by
    by_contra h; simpa [(xf j).supp _ h] using hxa j j
  have ai : ∀ j k, (a j).1 = (a k).1 → ((a j).2 : G ⧸ sub B) = (a k).2 → j = k := fun j k e e' => by
    by_contra h
    have := hxa j j
    rw [← (xf j).out, e, e', (xf j).out, hxa] at this
    simp [h] at this
  let Z : P ⊕ P → G → Prop := fun i g => (∃ j, (a j).1 = i ∧ ((a j).2 : G ⧸ sub B) = g) ∨ ∃ q ∉ Q, i = .inl q
  have hZ : Shape (sub B) Q Z := by
    refine ⟨fun i g b hb z => ?_, fun q hq g => .inr ⟨q, hq, rfl⟩, ?_⟩
    · simpa only [Z, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff b).2 hb, one_mul] using z
    · rintro q hq g (⟨j, e, -⟩ | ⟨_, _, ⟨⟩⟩)
      exact hq (by simpa [e] using aQ j)
  refine ⟨hZ, fun L Q' hQ hle hP m₁ m₂ c₁ c₂ d₁ d₂ hr => ?_⟩
  have S := sum_surj hp hf hZ hZ₁ hZ₂ hle hP m₁ m₂ c₁ c₂ fun v hv =>
    ⟨1, rfl, ∑ j, v (a j).1 (a j).2 • x j, sum_mem fun j _ => Submodule.smul_mem _ _ (hx j), by
      rintro i g (⟨k, rfl, e⟩ | ⟨q, hq, rfl⟩)
      · have : ∀ {v : P ⊕ P → G → O}, IsFn (sub B) (Q.disjSum Q) v → v (a k).1 g = v (a k).1 (a k).2 :=
          fun h => by rw [← h.out, ← e, h.out]
        simp [this hv, this (xf _), hxa]
      · have h : Sum.inl q ∉ Q.disjSum Q := by simpa
        simp [IsFn.supp hv _ h, (xf _).supp _ h]⟩
  have up : ∀ {F : Family O₀ P sub} {Z₁}, Shape (sub B) Q Z₁ → F.ChartAt f L Q Q Z₁ → F.ChartAt f L Q Q' Z₁ →
      ∀ v ∈ F.intg f L Q, ∃ w, push f w ∈ F.mod L Q' ∧ cut (Q.disjSum Q) (push f w) ∈ F.mod L Q ∧
        ∀ i g, Z i g → w i g = v i g := by
    intro F Z₁ hZ₁ c d v hv
    obtain ⟨w, w1, w2, w3⟩ := d.lift v (isFn_of_mem_intg hf hv)
    have e := c.ext w2 hv fun i g z => by
      by_cases hi : i ∈ Q.disjSum Q
      · simp [cut_of_mem hi, w3 i g z]
      · simp [cut_of_notMem hi, (isFn_of_mem_intg hf hv).supp i hi]
    refine ⟨w, w1, w2, ?_⟩
    rintro i g (⟨k, rfl, -⟩ | ⟨q, hq, rfl⟩)
    · exact hf (by simpa [cut_of_mem (aQ k)] using congrFun₂ e (a k).1 g)
    · exact w3 _ _ (hZ₁.inl q hq g)
  have lift : ∀ v : P ⊕ P → G → O, IsFn (sub L) (Q.disjSum Q) v → ∃ w, push f w ∈ (F.sum F').mod L Q' ∧
      cut (Q.disjSum Q) (push f w) ∈ (F.sum F').mod L Q ∧ ∀ i g, Z i g → w i g = v i g := fun v hv => by
    obtain ⟨t, rfl, w, w1, w2⟩ := S hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 w1
    obtain ⟨a', a1, a2, a3⟩ := up hZ₁ c₁ d₁ a ha
    obtain ⟨b', b1, b2, b3⟩ := up hZ₂ c₂ d₂ b hb
    refine ⟨a' + b', ?_⟩
    rw [push_add, cut_add]
    exact ⟨Submodule.add_mem_sup a1 b1, Submodule.add_mem_sup a2 b2, fun i g z => by
      simpa [a3 i g z, b3 i g z] using w2 i g z⟩
  have surj : ∀ v : P ⊕ P → G → O, IsFn (sub L) (Q'.disjSum Q') v → ∃ w, push f w ∈ (F.sum F').mod L Q' ∧
      ∀ i g, Z i g → w i g = v i g := fun v hv => by
    obtain ⟨a, a1, a2⟩ := d₁.surj v hv
    obtain ⟨b, b1, -, b2⟩ := lift _ (hv.sub (isFn_of_mem_intg hf a1)).cut
    refine ⟨a + b, by rw [push_add]; exact add_mem (Submodule.mem_sup_left a1) b1, fun i g z => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, b2 i g z]
    obtain ⟨k, rfl, -⟩ | ⟨q, hq, rfl⟩ := z
    · simp [cut_of_mem (aQ k)]
    · rw [cut_of_notMem (by simpa), add_zero, a2 _ _ (hZ₁.inl q hq g)]
  refine ⟨fun w w1 w2 => ?_, surj, lift⟩
  by_contra w0
  let K := (κ × sub B ⧸ (sub L).subgroupOf (sub B)) ⊕ ((Q' \ Q : Finset P) × G ⧸ sub L)
  have := Fintype.ofFinite K
  let pt : K → (P ⊕ P) × G :=
    Sum.elim (fun j => ((a j.1).1, (a j.1).2 * j.2.out.1)) fun j => (.inl j.1.1, j.2.out)
  have p1 : ∀ k, Z (pt k).1 (pt k).2 := by
    rintro (j | j)
    · exact .inl ⟨j.1, rfl, (QuotientGroup.mk_mul_of_mem _ j.2.out.2).symm⟩
    · exact .inr ⟨_, (Finset.mem_sdiff.1 j.1.2).2, rfl⟩
  have p2 : ∀ k, (pt k).1 ∈ Q'.disjSum Q' := by
    rintro (j | j)
    · exact Finset.disjSum_mono hQ hQ (aQ _)
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_sdiff.1 j.1.2).1
  have p3 : Function.Injective fun j => ((pt j).1, ((pt j).2 : G ⧸ sub L)) := by
    have no : ∀ j (q : (Q' \ Q : Finset P)), (a j).1 ≠ .inl q.1 := fun j q e =>
      (Finset.mem_sdiff.1 q.2).2 (by simpa [e] using aQ j)
    rintro (⟨j, b⟩ | ⟨q, b⟩) (⟨k, c⟩ | ⟨q', c⟩) e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
    · have e3 : (((a j).2 * b.out.1 : G) : G ⧸ sub B) = ((a k).2 * c.out.1 : G) :=
        QuotientGroup.eq.2 (hle (QuotientGroup.eq.1 e2))
      rw [QuotientGroup.mk_mul_of_mem _ b.out.2, QuotientGroup.mk_mul_of_mem _ c.out.2] at e3
      obtain rfl := ai j k e1 e3
      obtain rfl : b = c := by
        rw [← QuotientGroup.out_eq' b, ← QuotientGroup.out_eq' c, QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simpa [pt, mul_assoc] using QuotientGroup.eq.1 e2
      rfl
    · exact (no _ _ e1).elim
    · exact (no _ _ e1.symm).elim
    · obtain rfl : q = q' := Subtype.ext (Sum.inl_injective e1)
      obtain rfl : b = c := by simpa [pt] using e2
      rfl
  have : ∀ j : K, ∃ w : (F.sum F').mod L Q', ∀ k, w.1 (pt k).1 (pt k).2 = if j = k then 1 else 0 := fun j => by
    obtain ⟨v, v1, v2⟩ := exists_values (O := O) pt p2 p3 fun k => if j = k then 1 else 0
    obtain ⟨w, w1, w2⟩ := surj v v1
    exact ⟨⟨_, w1⟩, fun k => by simp [w2 _ _ (p1 k), v2]⟩
  choose y hy using this
  have li : LinearIndependent O₀ fun o : Option K => o.elim ⟨w, w1⟩ y := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h : ∀ k, c (some k) = 0 := fun k => by
      have e := congrFun₂ (congrArg Subtype.val hc) (pt k).1 (pt k).2
      simp [hy, w2 _ _ (p1 k)] at e
      rwa [Fintype.sum_eq_single k fun _ h => if_neg h, if_pos rfl] at e
    rintro (_ | k)
    · simpa [h, w0] using hc
    · exact h k
  have c1 : Nat.card K + 1 ≤ (Q'.card + ρ) * (sub L).index := by
    have := li.cardinal_le_rank.trans hr
    rwa [Cardinal.mk_fintype, Nat.cast_le, Fintype.card_option, ← Nat.card_eq_fintype_card] at this
  have c2 : Nat.card K = Fintype.card κ * (sub L).relIndex (sub B) + (Q' \ Q).card * (sub L).index := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card]; rfl
  have c3 := Nat.mul_le_mul_right ((sub L).relIndex (sub B)) hκ
  rw [c2, ← Finset.card_sdiff_add_card_eq_card hQ, ← Subgroup.relIndex_mul_index hle] at c1
  nlinarith

end Family

end ArtinSoluble.R.Bundle
