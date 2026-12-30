import Gln.GaussianModel.Cohomology.Formula.CokernelFunction
import Gln.GaussianModel.Cohomology.Formula.CokernelComparison
import Gln.GaussianModel.Cohomology.Formula.Minimax
import Gln.GaussianModel.Cohomology.Formula.Basic

noncomputable section
namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology
open RamanujanBound (IsHard)
open FormsAsCovers.Hall (wild wild_mono wild_of_lies mem_wild)
variable {R N J I : Type} [OpField R] [Ring N] [Norm N] [Neumann N] {ρ : R →+* N} {S T : Set Site} {z : J → R} {Λ : Set N} {x f x' y' ψ ψ' e : R} {ε : ℝ}

variable (T z ε ψ) in
structure Near : Prop where
  lies : Lies Tᶜ ψ
  near (j) : ‖z j * ψ - ψ * z j‖ ≤ ε

theorem Near.mixture (a : Near T z ψ ε) (b : Near T z ψ' ε) (i : e * e = e) {A : Set Site} (l : T ⊆ A) (o : Lies Aᶜ e) (oz : Lies A z) (oa : Lies A ψ) (ob : Lies A ψ') :
    Near T z (mixture e ψ ψ') ε := by
  have m : e ∈ lying R Tᶜ := o.mono (Set.compl_subset_compl.2 l)
  refine ⟨add_mem (mul_mem m a.lies) (mul_mem (sub_mem (one_mem _) m) b.lies), fun j => ?_⟩
  have k {e ψ} (o : e ∈ lying R Aᶜ) (l : ψ ∈ lying R A) (n : Near T z ψ ε) : ‖e * (z j * ψ - ψ * z j)‖ ≤ ‖e‖ * ε :=
    (Lies.apart o (sub_mem (mul_mem (oz.apply j) l) (mul_mem l (oz.apply j))) disjoint_compl_left).rank_mul.trans_le (by gcongr; exact n.near j)
  convert norm_add_le_of_le (k o oa a) (k (sub_mem (one_mem _) o) ob b) using 1
  · have c := (o.apart (oz.apply j) disjoint_compl_left).commute.eq
    congr 1; unfold Formula.mixture; linear_combination (norm := noncomm_ring) c * (ψ' - ψ)
  · rw [rank_one_sub i]; ring

theorem exists_mk_lies (c : T.Countable) {x : Sat R} (o : Lies Tᶜ x) : ∃ a : ℕ → R, UltraPower.mk _ a = x ∧ Lies Tᶜ a := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective _ x
  obtain ⟨g, e, l⟩ := o.exists_copy c (Nominal.lies a)
  exact ⟨_, (UltraPower.smul_mk ..).symm.trans e, l⟩

theorem tendsto_cokernelFun_elim (s t : System (FreeRing (J ⊕ ℕ))) {𝒰 : Ultrafilter I} (π : (I → R) →+* N) (lim : ∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖π x‖)) (x f : R) (ψ : I → R)
    (z : J → R) (l : ℕ → I → R) : letI ρ := π.comp (Pi.constRingHom I R)
    Tendsto (fun i => cokernelOnFormula s t x f (ψ i) (Sum.elim z (l · i))) 𝒰 (𝓝 (cokernelOnFormula s t (ρ x) (ρ f) (π ψ) (Sum.elim (ρ ∘ z) (π ∘ l)))) := by
  have := tendsto_cokernelOnFormula s t π lim (fun _ => x) (fun _ => f) ψ (Sum.elim (fun j _ => z j) l)
  rw [Sum.comp_elim] at this
  exact this.congr fun i => congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

theorem coker_self {x f ψ : N} {U} (k : x ∈ keeping U) : coker x f ψ U U = 0 := relDim_of_le (le_sup_of_le_right (mem_keeping.1 k))

theorem relDim_eq_coker_sub {x f ψ : N} {U I V : Submodule N N} (i : x * x = x) (a : V ≤ I) (b : I ≤ U) (kU : x ∈ keeping U) (kI : x ∈ keeping I) (kV : x ∈ keeping V) :
    exc I (V ⊔ ⨆ k, img U (cond k (f * ψ * x) (1 - x))) = coker x f ψ U V - coker x f ψ U I := by
  have k {V} (k : x ∈ keeping V) : coker x f ψ U V = exc U (V ⊔ ⨆ k, img U (cond k (f * ψ * x) (1 - x))) := by
    have p := relDim_split_idempotent i kU (keeping_sup (U := img U (f * ψ * x)) (mem_keeping.2 (by simp [mul_assoc, i])) k)
    have q := relDim_sup U (img U (1 - x)) (img U (f * ψ * x) ⊔ V)
    rw [sup_eq_left.2 (mem_keeping.1 (sub_mem (one_mem _) kU))] at q
    rw [coker, iSup_bool_eq, Bool.cond_true, Bool.cond_false, sup_comm V, sup_assoc, sup_left_comm]; linarith
  rw [k kV, k kI]; generalize (⨆ k, img U _) = G
  have := relDim_sup U I (V ⊔ G)
  rw [← sup_assoc, sup_eq_left.2 a, sup_eq_left.2 b] at this; linarith

theorem plus_along {N' : Type} [Ring N'] [Norm N'] [Neumann N'] {B : Subring N} {U V} (F : IsFormula B U V) (j : N →+* N') (x f : N) :
    plus (B.map j) (gain (j x) (j f) (along j U)) (along j U) (along j V) ≤ plus B (gain x f U) U V := by
  refine (F.along (C := B.map j) fun b m => ⟨b, m, rfl⟩).plus_le fun W d lo hi => ?_
  obtain ⟨t, e⟩ := d.lift (j.comp B.subtype) fun _ ⟨b, m, e⟩ => ⟨⟨b, m⟩, e⟩
  have w : Definable B _ := ⟨t, rfl⟩
  replace d := (w.inf F.top).sup F.bot
  refine le_of_eq_of_le ?_ (le_plus bddAbove_gain d le_sup_right (sup_le inf_le_right F.le))
  have k (x) := ((F.top.mono le_top).img (f := x) trivial).relDim_along (j := j) d
  rw [along_sup, w.along_inf F.top, along_space, e, inf_eq_left.2 hi, sup_eq_left.2 lo] at k
  simp only [gain, ← k, along_img]

variable (S z x f x' y') in
structure Bound : Prop where
  c : S.Countable
  lies : Lies S z
  hx : IsHom S z x
  hf : IsHom S z f
  hx' : IsHom S z x'
  hy' : IsHom S z y'
  i : x * x = x
  i' : x' * x' = x'
  j' : y' * y' = y'
  le : Dominated (ratWords S z) x f x' y'

omit [Norm N] [Neumann N] in
theorem definable_lift {z : J → N} {l : ℕ → N} (h : ∀ n, l n ∈ Λ) (t : System (FreeRing (J ⊕ ℕ))) : Definable (words z Λ) (t.space (FreeRing.lift (Sum.elim z l))) := by
  let v (a) : words z Λ := ⟨Sum.elim z l a, a.rec (arrow_mem_words z Λ) fun n => mem_words (h n)⟩
  exact t.definable fun b => Eq.subst (motive := (· ∈ words z Λ)) congr($(comp_lift (words z Λ).subtype v) b) (FreeRing.lift v b).2

variable [IsHard (lin R)] [Saturated R] [Finite J]

namespace Bound
variable (h : Bound S z x f x' y')
include h

theorem limit {𝒰 : Ultrafilter I} (π : (I → R) →+* N) (lim : ∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖π x‖)) (e : ρ = π.comp (Pi.constRingHom I R)) :
    Coeffs ρ S (π '' {a | Lies Sᶜ a}) ∧ Dominated (words (ρ ∘ z) (π '' {a | Lies Sᶜ a})) (ρ x) (ρ f) (ρ x') (ρ y') := by
  have co : Coeffs ρ S (π '' {a | Lies Sᶜ a}) := by
    subst e
    refine ⟨Set.image_subset_iff.2 fun a l => ?_, S, h.c, fun x l => ⟨fun _ => x, l.of fun _ e => funext fun _ => e, rfl⟩⟩
    obtain ⟨T, s, c, l⟩ := Lies.exists_countable l
    exact mem_off.2 ⟨T, c, Set.subset_compl_iff_disjoint_left.1 s, mem_wild.2 fun x o => .map (x := fun _ => x) (funext fun i => (o.apart (l.apply i) disjoint_compl_left).commute) π⟩
  refine ⟨co, fun U V F => ?_⟩
  obtain ⟨l, o, k⟩ := exists_shape (U := (cond · U V)) (A := {a : I → R | Lies Sᶜ a}) ⟨0, .of_fixed fun g => funext fun _ => smul_zero g⟩ (Bool.forall_bool.2 ⟨F.bot, F.top⟩)
  obtain ⟨s, t, rfl, rfl, le⟩ : ∃ s t : System _, s.space (FreeRing.lift (Sum.elim (ρ ∘ z) (π ∘ l))) = U ∧ t.space (FreeRing.lift (Sum.elim (ρ ∘ z) (π ∘ l))) = V ∧
      ∀ φ : _ →+* R, t.space φ ≤ s.space φ :=
    let ⟨m, a⟩ := k true; let ⟨n, b⟩ := k false; ⟨(shape J m).sup (shape J n), _, by simpa [a, b] using F.le, b, by simp⟩
  obtain ⟨T, d, cT, o⟩ := (lies_pi.2 o).exists_countable
  rw [Set.subset_compl_iff_disjoint_left] at d
  choose ψ oψ near good using fun n : ℕ => frequently_homs.1 (frequently_generic (κ := Unit) h.c h.lies (fun _ => h.hx') (fun _ => h.i') (fun _ => h.hy')
    (fun _ => co) (fun _ => F) (Nat.one_div_pos_of_nat (n := n))) T cT d _ (Nat.one_div_pos_of_nat (n := n))
  have same (a b c : R) : ∀ᶠ L in limits R 𝒰, cokernelOnFormula s t a b c (Sum.elim z (L ∘ l)) = cokernelOnFormula s t (ρ a) (ρ b) (ρ c) (Sum.elim (ρ ∘ z) (π ∘ l)) := by
    filter_upwards [tendsto_cokernelFun_limits s t 𝒰 a b c (Sum.elim (fun j _ => z j) l), eventually_all.2 fun j => Limit.const 𝒰 (z j)] with L p q
    have := tendsto_nhds_unique p (tendsto_cokernelOnFormula s t π lim ..)
    rw [Sum.comp_elim, Sum.comp_elim, show L ∘ _ = z from funext q] at this
    exact e ▸ this
  have := Saturated.neBot (R := R) 𝒰
  obtain ⟨L, ⟨⟨a, b⟩, c⟩, o⟩ := ((((same x 0 0).and (same f 0 0)).and (eventually_countable_forall.2 fun n => same x' y' (ψ n))).and
    (eventually_countable_forall.2 fun n => Limit.lies (U := 𝒰) (.of_forall (o.apply n).apply))).exists
  have rat := definable_lift (z := z) (l := L ∘ l) (Λ := lying R Sᶜ) fun n => (o n).mono d.subset_compl_left
  have G : IsFormula (ratWords S z) _ _ := ⟨rat s, rat t, le _⟩
  simp only [cokernelOnFormula, coker, map_zero, zero_mul, img_zero, bot_sup_eq] at a b
  rw [gain, ← a, ← b]
  refine (h.le _ _ G).trans (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨A, cA, dA, δ, δ0, k⟩ := eventually_homs.1 (eventually_plus_le (ρ := .id R) h.hx' y' (coeffs_lying h.c).off G (half_pos pos))
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (lt_min δ0 (half_pos pos))
  rw [lt_min_iff] at small
  have oS : Lies S (x', y', z) := lies_prod.2 ⟨h.hx'.lies, lies_prod.2 ⟨h.hy'.lies, h.lies⟩⟩
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ ((h.c.union cT).union cA)
  obtain ⟨g, fix, og⟩ := exists_move_into (oψ n) (h.c.union cT) (Set.infinite_range_of_injective inj) (Set.disjoint_right.2 (by grind))
  have p := oS.fixed (g := g) fun _ m => fix _ (.inl m)
  have q : g • (L ∘ l) = L ∘ l := (lies_pi.2 o).fixed fun _ m => fix _ (.inr m)
  simp only [Prod.smul_mk, Prod.mk.injEq] at p
  refine (k (g • ψ n) (og.mono (by rw [Set.disjoint_left] at dA; intro; grind)) fun j => ?_).trans ?_
  · simpa [-rank_smul, smul_sub, show g • z j = z j from congrFun p.2.2 j] using (rank_smul g _).trans_le ((near n j).trans small.1.le)
  have r := cokernelFun_map s t (MulSemiringAction.toRingHom _ R g) x' y' (ψ n) (Sum.elim z (L ∘ l))
  rw [Sum.comp_elim, c] at r
  change cokernelOnFormula s t (g • x') (g • y') (g • ψ n) (Sum.elim (g • z) (g • L ∘ l)) = _ at r
  simp only [p, q] at r
  have := (abs_le.1 (good n ())).2
  simp only [cokernelOnFormula, RingHom.id_apply] at r ⊢; linarith

theorem exists_pair (cT : T.Countable) (big : T.Infinite) (d : Disjoint S T) (co : Coeffs ρ S Λ) {w : ℕ → N} (hw : ∀ n, w n ∈ wild ρ T) {s t : System (FreeRing (J ⊕ ℕ))}
    {U V} (F : IsFormula (words (ρ ∘ z) Λ) U V) (eU : s.space (FreeRing.lift (Sum.elim (ρ ∘ z) w)) = U) (eV : t.space (FreeRing.lift (Sum.elim (ρ ∘ z) w)) = V)
    {σ : Type} [Fintype σ] (u i v : σ → System (FreeRing (J ⊕ ℕ))) (le : ∀ (k) {N : Type} [Ring N] (φ : _ →+* N), (v k).space φ ≤ (i k).space φ ∧ (i k).space φ ≤ (u k).space φ)
    (pos : 0 < ε) : ∃ ψ ψ', (Near T z ψ ε ∧ Near T z ψ' ε ∧ cokernelOnFormula s t (ρ x') (ρ y') (ρ ψ') (Sum.elim (ρ ∘ z) w) ≤ plus (words (ρ ∘ z) Λ) (gain (ρ x') (ρ y') U) U V + ε) ∧
      ∀ k (l : ℕ → R), Lies T l → cokernelOnFormula (u k) (v k) x f ψ (Sum.elim z l) - cokernelOnFormula (u k) (i k) x f ψ (Sum.elim z l) -
        (cokernelOnFormula (u k) (v k) x' y' ψ' (Sum.elim z l) - cokernelOnFormula (u k) (i k) x' y' ψ' (Sum.elim z l)) ≤ ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (4 * Fintype.card σ + 1)
  have : 0 ≤ Fintype.card σ * η := by positivity
  have : Nonempty {l : ℕ → R // Lies T l} := ⟨0, lies_pi.2 fun _ => (lying R T).zero_mem⟩
  have large {α : Type} [MulAction Laurent.Sym α] [Nominal α] (a : α) : ∃ A, A.Countable ∧ S ⊆ A ∧ T ⊆ A ∧ Lies A a :=
    let ⟨A, c, l⟩ := exists_lies a; ⟨_, (h.c.union cT).union c, by grind, by grind, l.mono (by simp)⟩
  have rat {A} {a : R} (l : Lies A a) : a ∈ wild (.id R) A := wild_of_lies (ρ := .id R) l
  have letters {A l} (a : S ⊆ A) (b : T ⊆ A) (o : Lies T (l : ℕ → R)) : ∀ v, Sum.elim z l v ∈ wild (.id R) A :=
    Sum.rec (fun j => rat ((h.lies.apply j).mono a)) fun n => rat ((o.apply n).mono b)
  refine Exists.elim (minimax (Ψ := {p : R × R // Near T z p.1 ε ∧ Near T z p.2 ε ∧
      cokernelOnFormula s t (ρ x') (ρ y') (ρ p.2) (Sum.elim (ρ ∘ z) w) ≤ plus (words (ρ ∘ z) Λ) (gain (ρ x') (ρ y') U) U V + ε}) (Λ := {l : ℕ → R // Lies T l}) (c := 4 * η)
    (fun k p l => cokernelOnFormula (u k) (v k) x f p.1.1 (Sum.elim z l) - cokernelOnFormula (u k) (i k) x f p.1.1 (Sum.elim z l) -
      (cokernelOnFormula (u k) (v k) x' y' p.1.2 (Sum.elim z l) - cokernelOnFormula (u k) (i k) x' y' p.1.2 (Sum.elim z l))) (by positivity) ?_ ?_ ?_)
    fun p k => ⟨_, _, p.2, fun s l o => (k s ⟨l, o⟩).trans (by linarith)⟩
  · rintro ⟨⟨a, a'⟩, p⟩ ⟨⟨b, b'⟩, q⟩ r r0 r1
    obtain ⟨A, c, sS, sT, o⟩ := large (a, b, a', b')
    simp only [lies_prod] at o
    obtain ⟨e, j, rfl, oe⟩ := exists_fresh_idem R c r0 r1
    refine ⟨⟨(mixture e a b, mixture e a' b'), p.1.mixture q.1 j sT oe (h.lies.mono sS) o.1 o.2.1, p.2.1.mixture q.2.1 j sT oe (h.lies.mono sS) o.2.2.1 o.2.2.2, ?_⟩, fun k l => ?_⟩
    · have l : ∀ v, Sum.elim (ρ ∘ z) w v ∈ wild ρ A := Sum.rec (fun j => wild_of_lies ((h.lies.apply j).mono sS)) fun n => wild_mono (hw n) sT
      have := (cokernelFun_mixture s t c j oe (wild_of_lies (h.hx'.lies.mono sS)) (wild_of_lies (h.hy'.lies.mono sS)) (wild_of_lies o.2.2.1) (wild_of_lies o.2.2.2) l l).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left p.2.2 r0) (mul_le_mul_of_nonneg_left q.2.2 (sub_nonneg.2 r1)))
      simp only [mixture_self, ← add_mul] at this
      simpa [mixture] using this
    have m (s t) {x f a b : R} (hx : IsHom S z x) (hf : IsHom S z f) (oa : Lies A a) (ob : Lies A b) :=
      cokernelFun_mixture s t c j oe (rat (hx.lies.mono sS)) (rat (hf.lies.mono sS)) (rat oa) (rat ob) (letters sS sT l.2) (letters sS sT l.2)
    simp only [mixture_self, RingHom.id_apply] at m
    simp only [m _ _ h.hx h.hf o.1 o.2.1, m _ _ h.hx' h.hy' o.2.2.1 o.2.2.2]; linarith
  · rintro P k ⟨l, p⟩ ⟨l', q⟩ r r0 r1
    obtain ⟨C, dC, cC, oC⟩ := (lies_pi.2 fun a : P => lies_prod.2 ⟨a.1.2.1.lies, a.1.2.2.1.lies⟩).exists_countable
    obtain ⟨e, j, rfl, oe⟩ := exists_fresh_idem R ((h.c.union cC).union cT) r0 r1
    have sS : S ⊆ S ∪ C ∪ T := by grind
    have sT : T ⊆ S ∪ C ∪ T := by simp
    replace dC := d.union_left (Set.subset_compl_iff_disjoint_right.1 dC)
    have me : e ∈ lying R (S ∪ C)ᶜ := oe.mono (by grind)
    obtain ⟨g, fix, og⟩ := exists_move_into (a := fun n => mixture e (l n) (l' n)) (lies_pi.2 fun n => add_mem (mul_mem me ((p.apply n).mono dC.subset_compl_left))
      (mul_mem (sub_mem (one_mem _) me) ((q.apply n).mono dC.subset_compl_left))) (h.c.union cC) big dC
    refine ⟨⟨_, og.mono (by rw [Set.compl_inter_self, Set.empty_union])⟩, fun a m => ?_⟩
    have o := lies_prod.1 (oC.apply ⟨a, m⟩)
    have m (s t) {x f a : R} (hx : IsHom S z x) (hf : IsHom S z f) (o : Lies C a) : cokernelOnFormula s t x f a (Sum.elim z (g • fun n => mixture e (l n) (l' n))) =
        ‖e‖ * cokernelOnFormula s t x f a (Sum.elim z l) + (1 - ‖e‖) * cokernelOnFormula s t x f a (Sum.elim z l') := by
      have m := rat (o.mono (by grind : C ⊆ S ∪ C ∪ T))
      rw [cokernelFun_smul s t (by simp [hx.lies.mono, hf.lies.mono, o.mono, h.lies.mono]) fix,
        ← cokernelFun_mixture s t ((h.c.union cC).union cT) j oe (rat (hx.lies.mono sS)) (rat (hf.lies.mono sS)) m m (letters sS sT p) (letters sS sT q), mixture_self]
      congr; ext (_ | _) <;> simp
    simp only [m _ _ h.hx h.hf o.1, m _ _ h.hx' h.hy' o.2]; linarith
  intro I 𝒰 l
  let mk := Neumann.Ultra.mk 𝒰 (R := fun _ => N)
  have lim := Neumann.Ultra.tendsto_norm 𝒰 (R := fun _ => N)
  obtain ⟨N', _, _, _, j, π, lim, e⟩ : ∃ (N' : Type) (_ : Ring N') (_ : Norm N') (_ : Neumann N') (j : N →+* N') (π : (I → R) →+* N'),
      (∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖π x‖)) ∧ j.comp ρ = π.comp (Pi.constRingHom I R) :=
    ⟨_, _, _, inferInstance, mk.comp (Pi.constRingHom I N), mk.comp (ρ.compLeft I), fun x => (lim (ρ ∘ x)).congr fun _ => Neumann.norm_map ρ _, rfl⟩
  obtain ⟨co', dom⟩ := h.limit π lim e
  have co₁ : Coeffs (j.comp ρ) S (j '' Λ) := ⟨Set.image_subset_iff.2 fun a m => 
    let ⟨T, c, d, m⟩ := mem_off.1 (co.off m); mem_off.2 ⟨T, c, d, mem_wild.2 fun x o => (mem_wild.1 m x o).map j⟩,
    co.fresh.imp fun _ k => ⟨k.1, fun x o => ⟨_, k.2 x o, rfl⟩⟩⟩
  have eq : words (j.comp ρ ∘ z) (j '' Λ) = (words (ρ ∘ z) Λ).map j := by rw [words, words, RingHom.map_closure, Set.image_union, ← Set.range_comp]; rfl
  have F₁ := F.along (j := j) fun b m => eq.ge ⟨b, m, rfl⟩
  have df (k) := definable_lift (z := j.comp ρ ∘ z) (l := fun n => π fun i => (l k i).1 n) (Λ := π '' {a | Lies Sᶜ a}) fun n =>
    ⟨_, ⟨T, d.subset_compl_left, cT, fun g f => funext fun i => ((l k i).2.apply n).fixed f⟩, rfl⟩
  have Fi (k) : IsFormula _ _ _ := ⟨df k (u k), df k (i k), (le ..).2⟩
  have Fv (k) : IsFormula _ _ _ := ⟨df k (u k), df k (v k), (le ..).1.trans (le ..).2⟩
  have gen {x f} (hx : IsHom S z x) (idem : x * x = x) (hf : IsHom S z f) := frequently_homs.1 (frequently_generic (κ := Option (σ ⊕ σ)) h.c h.lies (fun _ => hx) (fun _ => idem)
    (fun _ => hf) (Λ := Option.rec _ fun _ => _) (Option.rec co₁ fun _ => co') (U := Option.rec _ (Sum.rec _ _)) (V := Option.rec _ (Sum.rec _ _))
    (Option.rec F₁ (Sum.rec Fi Fv)) (half_pos η0)) T cT d ε pos
  obtain ⟨ψ, o, n, p⟩ := gen h.hx h.i h.hf
  obtain ⟨ψ', o', n', q⟩ := gen h.hx' h.i' h.hy'
  simp only [Option.forall, Sum.forall, abs_le] at p q
  refine ⟨⟨(ψ, ψ'), ⟨o, n⟩, ⟨o', n'⟩, ?_⟩, fun k => ?_⟩
  · rw [← cokernelFun_map s t j, cokernelOnFormula, ← comp_lift, ← along_space s, ← along_space t, eU, eV]
    have := q.1.2
    rw [eq] at this; simp only [RingHom.comp_apply] at this; linarith [plus_along F j (ρ x') (ρ y')]
  have c (s t) (a b c : R) : Tendsto (fun i => cokernelOnFormula s t a b c (Sum.elim z (l k i))) 𝒰
      (𝓝 (cokernelOnFormula s t (j.comp ρ a) (j.comp ρ b) (j.comp ρ c) (Sum.elim (j.comp ρ ∘ z) fun n => π fun i => (l k i).1 n))) :=
    e ▸ tendsto_cokernelFun_elim s t π lim a b (fun _ => c) z fun n i => (l k i).1 n
  refine (((c ..).sub (c ..)).sub ((c ..).sub (c ..))).eventually_le_const ?_
  have := dom.sub_le (by rw [← map_mul, h.i]) (by rw [← map_mul, h.i']) (by rw [← map_mul, h.j'])
    (fun d => ⟨h.hx.keeps co'.off d, h.hf.keeps co'.off d, h.hx'.keeps co'.off d, h.hy'.keeps co'.off d⟩) (Fi k) ⟨df k (i k), df k (v k), (le ..).1⟩
  unfold cokernelOnFormula; linarith [(p.2.1 k).1, (p.2.2 k).2, (q.2.1 k).2, (q.2.2 k).1]

end Bound

omit [IsHard (lin R)] [Saturated R] in
theorem limit_le {K : Type} [OpField K] {A : Set Site} (π : (ℕ → R) →+* K) (lim : ∀ x, Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 ‖π x‖))
    (lift : ∀ x : K, Lies Aᶜ x → ∃ a, π a = x ∧ Lies Aᶜ a) (cA : A.Countable) (big : T.Infinite) (dA : Disjoint A T) (lies : Lies A (z, x, f, x', y')) {ψ ψ' : ℕ → R}
    (o : Lies A ψ) (o' : Lies A ψ') (le : ∀ (n) (k : Fin n × Fin n × Fin n) (l : ℕ → R), Lies T l →
      letI v := shape J k.2.2; letI i := (shape J k.2.1).sup v; letI u := (shape J k.1).sup i
      cokernelOnFormula u v x f (ψ n) (Sum.elim z l) - cokernelOnFormula u i x f (ψ n) (Sum.elim z l) - (cokernelOnFormula u v x' y' (ψ' n) (Sum.elim z l) - cokernelOnFormula u i x' y' (ψ' n) (Sum.elim z l)) ≤ 1 / (n + 1))
    {U I V} : letI δ := π.comp (Pi.constRingHom ℕ R)
    IsFormula (ratWords A (δ ∘ z)) U I → IsFormula (ratWords A (δ ∘ z)) I V →
      coker (δ x) (δ f) (π ψ) U V - coker (δ x) (δ f) (π ψ) U I ≤ coker (δ x') (δ y') (π ψ') U V - coker (δ x') (δ y') (π ψ') U I := fun a b => by
  have sub := words_mono (z := π.comp (Pi.constRingHom ℕ R) ∘ z) (Λ := lying K Aᶜ) (Λ' := π '' {a | Lies Aᶜ a}) fun _ o => (lift _ o).imp fun _ => .symm
  obtain ⟨l, ol, k⟩ := exists_shape (U := ![U, I, V]) (A := {a : ℕ → R | Lies Aᶜ a}) ⟨0, lies_pi.2 fun _ => (lying R Aᶜ).zero_mem⟩
    (Fin.cases (a.top.mono sub) (Fin.forall_fin_two.2 ⟨a.bot.mono sub, b.bot.mono sub⟩))
  choose m k using k
  obtain ⟨g, fix, og⟩ := exists_move_into (lies_pi.2 ol) cA big dA
  have c (s t x f ψ) := tendsto_cokernelFun_elim s t π lim x f ψ z l
  let v := shape J (m 2); let i := (shape J (m 1)).sup v; let u := (shape J (m 0)).sup i
  refine sub_nonpos.1 (le_of_eq_of_le ?_ (le_of_tendsto_of_tendsto (((c u v x f ψ).sub (c u i x f ψ)).sub ((c u v x' y' ψ').sub (c u i x' y' ψ')))
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop) ?_))
  · simp only [cokernelOnFormula, u, i, v, System.space_sup, k, Matrix.cons_val, sup_eq_left.2 b.le, sup_eq_left.2 a.le]
  filter_upwards [(eventually_all.2 fun k => eventually_gt_atTop (m k)).filter_mono Nat.hyperfilter_le_atTop] with n lt
  have := le n (⟨_, lt 0⟩, ⟨_, lt 1⟩, ⟨_, lt 2⟩) (g • (l · n)) (lies_pi.2 fun k => ((og.apply k).apply n).mono (by simp))
  simp only [lies_prod] at lies
  have p : Lies A (x, f, ψ n, z) := by simp [lies, o.apply]
  have q : Lies A (x', y', ψ' n, z) := by simp [lies, o'.apply]
  simpa only [cokernelFun_smul _ _ p fix, cokernelFun_smul _ _ q fix] using this

theorem transfer (c : S.Countable) (lies : Lies S z) (hx : IsHom S z x) (hf : IsHom S z f) (hx' : IsHom S z x') (hy' : IsHom S z y') (i : x * x = x)
    (i' : x' * x' = x') (j' : y' * y' = y') (h : Dominated (ratWords S z) x f x' y') (co : Coeffs ρ S Λ) :
    Dominated (words (ρ ∘ z) Λ) (ρ x) (ρ f) (ρ x') (ρ y') := by
  intro U V F
  obtain ⟨w, mem, k⟩ := exists_shape (z := ρ ∘ z) (π := id) (A := Λ) (U := (cond · U V)) (let ⟨T, _, k⟩ := co.fresh; ⟨_, k 0 (lying R Tᶜ).zero_mem⟩) (by simp [F.top, F.bot])
  obtain ⟨⟨s, (eU : _ = U)⟩, t', (eV : _ = V)⟩ := And.intro (k true) (k false)
  obtain ⟨T, cT, big, d, hw⟩ : ∃ T : Set Site, T.Countable ∧ T.Infinite ∧ Disjoint S T ∧ ∀ n, w n ∈ wild ρ T := by
    obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
    obtain ⟨T, c, m, l⟩ := Site.exists_large (((eventually_countable_forall (l := Site.large) (p := fun T n => w n ∈ wild ρ (T \ S))).2 fun n => co.off (mem n)).and (Site.eventually_subset (Set.countable_range u)))
    exact ⟨T \ S, c.mono Set.sdiff_subset, Set.infinite_of_injective_forall_mem inj fun n => ⟨l ⟨n, rfl⟩, new n⟩, Set.disjoint_sdiff_right, m⟩
  choose ψ ψ' good le using fun n : ℕ => Bound.exists_pair ⟨c, lies, hx, hf, hx', hy', i, i', j', h⟩ cT big d co hw F eU eV (σ := Fin n × Fin n × Fin n)
    (fun k => (shape J k.1).sup ((shape J k.2.1).sup (shape J k.2.2))) (fun k => (shape J k.2.1).sup (shape J k.2.2)) (shape J ·.2.2) (by simp) (Nat.one_div_pos_of_nat (n := n))
  let 𝒰 := hyperfilter ℕ
  let π := UltraPower.mk (F := R) 𝒰
  let δ := π.comp (Pi.constRingHom ℕ R)
  have zero : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨A, cA, sS, dA, o, o'⟩ : ∃ A : Set Site, A.Countable ∧ S ⊆ A ∧ Disjoint A T ∧ Lies A ψ ∧ Lies A ψ' :=
    let ⟨C, s, k, l⟩ := (lies_prod.2 ⟨lies_pi.2 fun n => (good n).1.lies, lies_pi.2 fun n => (good n).2.1.lies⟩).exists_countable
    ⟨S ∪ C, c.union k, by simp, d.union_left (Set.subset_compl_iff_disjoint_right.1 s), lies_prod.1 (l.mono (by simp))⟩
  have const {x} (h : IsHom S z x) : IsHom A (δ ∘ z) (δ x) := ⟨UltraPower.lies_mk _ fun _ => h.lies.mono sS, fun j => (h.commute j).map δ⟩
  have hom {x f ψ} (hx : IsHom S z x) (hf : IsHom S z f) (o : Lies A ψ) (n : ∀ n : ℕ, Near T z (ψ n) (1 / (n + 1))) : ∀ k, IsHom A (δ ∘ z) (cond k (δ f * π ψ * δ x) (1 - δ x)) :=
    Bool.rec ⟨(lying _ A).sub_mem (one_mem _) (const hx).lies, fun j => .sub_right (.one_right _) ((const hx).commute j)⟩
      ⟨(lying _ A).mul_mem (mul_mem (const hf).lies (UltraPower.lies_mk _ o.apply)) (const hx).lies, fun j => .mul_right (((const hf).commute j).mul_right <|
        (π.map_mul ..).symm.trans (((UltraPower.mk_eq_mk _).2 (squeeze_zero (by simp) (fun i => (n i).near j) zero)).trans (π.map_mul ψ fun _ => z j))) ((const hx).commute j)⟩
  have idem {N : Type} [Ring N] (φ : R →+* N) {x} (i : x * x = x) : φ x * φ x = φ x := by rw [← map_mul, i]
  obtain ⟨N', _, _, _, μ, ρ', lim, e⟩ : ∃ (N' : Type) (_ : Ring N') (_ : Norm N') (_ : Neumann N') (μ : (ℕ → N) →+* N') (ρ' : Sat R →+* N'),
      (∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖μ x‖)) ∧ ∀ x, ρ' (π x) = μ (ρ ∘ x) :=
    ⟨_, _, _, inferInstance, Neumann.Ultra.mk 𝒰, π.liftOfSurjective (UltraPower.mk_surjective _) ⟨(Neumann.Ultra.mk 𝒰).comp (ρ.compLeft ℕ), fun x m =>
      ((Neumann.Ultra.mk_eq_mk _).2 (by simpa [Neumann.norm_map ρ] using ((UltraPower.mk_eq_zero _).1 m).norm)).trans (map_zero _)⟩, Neumann.Ultra.tendsto_norm 𝒰,
      fun _ => π.liftOfRightInverse_comp_apply ..⟩
  let j := μ.comp (Pi.constRingHom ℕ N)
  have df := definable_lift (z := ρ' ∘ δ ∘ z) (l := j ∘ w) (Λ := off ρ' A) fun n => mem_off.2 ⟨T, cT, dA, mem_wild.2 fun x o => by
    obtain ⟨x, rfl, l⟩ := exists_mk_lies cT o
    exact (e x).symm ▸ Commute.map (x := ρ ∘ x) (y := fun _ => w n) (funext fun i => mem_wild.1 (hw n) _ (l.apply i)) μ⟩
  have letters : Sum.elim (ρ' ∘ δ ∘ z) (j ∘ w) = j ∘ Sum.elim (ρ ∘ z) w := funext (Sum.rec (fun _ => e _) fun _ => rfl)
  have F' : IsFormula _ _ _ := ⟨df (shape J s), df (shape J t'), by rw [letters, ← comp_lift, ← along_space, ← along_space]; exact along_mono (eU ▸ eV ▸ F.le)⟩
  have key := compare cA (lies_pi.2 fun j => UltraPower.lies_mk _ fun _ => (lies.apply j).mono sS) (hom hx hf o fun n => (good n).1) (hom hx' hy' o' fun n => (good n).2.1)
    ?_ le_rfl F'
  · have k {x} (hx : IsHom S z x) (t) := (const hx).keeps le_rfl (df t)
    simp only [Bool.apply_cond ρ', map_mul, map_sub, map_one] at key
    rw [relDim_eq_coker_sub (x := ρ' (δ x)) (idem (ρ'.comp δ) i) F'.le le_rfl (k hx _) (k hx _) (k hx _),
      relDim_eq_coker_sub (x := ρ' (δ x')) (idem (ρ'.comp δ) i') F'.le le_rfl (k hx' _) (k hx' _) (k hx' _), coker_self (k hx _), coker_self (k hx' _), sub_zero, sub_zero, letters] at key
    have t (x f ψ) : Tendsto (fun n => coker (ρ x) (ρ f) (ρ (ψ n)) U V) 𝒰 (𝓝 (cokernelOnFormula (shape J s) (shape J t') (ρ' (δ x)) (ρ' (δ f)) (ρ' (π ψ)) (j ∘ Sum.elim (ρ ∘ z) w))) := by
      simp only [δ, RingHom.comp_apply, e, ← eU, ← eV]
      exact tendsto_cokernelOnFormula _ _ μ lim _ _ _ fun a _ => Sum.elim (ρ ∘ z) w a
    have keep := (show Definable (words (ρ ∘ z) (wild ρ T)) V from eV ▸ definable_lift hw (shape J t')).tendsto (words_le (B := nearCommutant (𝒰 : Filter ℕ) (ρ ∘ ψ))
      (fun j => squeeze_zero (by simp) (fun n => by simpa using (Neumann.norm_map ρ _).trans_le ((good n).1.near j)) zero)
      fun w m => tendsto_const_nhds.congr fun n => by simp [(mem_wild.1 m _ (good n).1.lies).eq])
    have lo := ge_of_tendsto' ((t x f ψ).add keep) fun n => gain_le_coker (ρ (ψ n)) le_rfl (hx.keeps co.off F.bot)
    have hi := le_of_tendsto_of_tendsto' (t x' y' ψ') (zero.const_add (plus (words (ρ ∘ z) Λ) (gain (ρ x') (ρ y') U) U V)) fun n =>
      (congrArg₂ (coker _ _ _) eU eV).ge.trans (good n).2.2
    rw [add_zero] at lo hi
    exact lo.trans (key.trans hi)
  intro U I V a b
  have k {x W} (hx : IsHom S z x) (d : Definable (ratWords A (δ ∘ z)) W) : δ x ∈ keeping W := (const hx).keeps (ρ := .id _) (coeffs_lying cA).off d
  rw [relDim_eq_coker_sub (idem δ i) b.le a.le (k hx a.top) (k hx a.bot) (k hx b.bot), relDim_eq_coker_sub (idem δ i') b.le a.le (k hx' a.top) (k hx' a.bot) (k hx' b.bot)]
  exact limit_le π (UltraPower.tendsto_rank 𝒰) (fun _ => exists_mk_lies cA) cA big dA
    (by simp [hx.lies.mono sS, hf.lies.mono sS, hx'.lies.mono sS, hy'.lies.mono sS, lies.mono sS]) o o' le a b

end GaussianCohomology.Formula
