import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ErrorTerm
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.Site
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ χ₀ : S.X} {i : ν} {b : S.β}
  {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ} {N : S.Comp U} {T : Stage C A ν} {P : BallNeighbourhood χ₀} {ℱ : Filter S.X} {s : S.X → C}
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ι : Λ →+* C} {B : S.Blocks}

theorem germ_sum {n : Type} (t : Finset n) (f : n → S.X → C) :
    ∑ j ∈ t, (Germ.ofFun (f j) : Germ ℱ C) = Germ.ofFun (∑ j ∈ t, f j) := (map_sum (Germ.coeRingHom ℱ) ..).symm

theorem bd_form {Γ : Type} {α : S.X → (Γ → C) →ₗ[C] C} (h : P.Form α) {k : ℕ → Γ → C} (hk : ∀ g, Bd (k · g)) :
    Bd fun n => α (S.seq χ₀ n) (k n) := by
  induction h with
  | zero => exact Asymptotics.isBigO_zero ..
  | coord a j => simpa using ((tendsto_reg a).isBigO_one C).mul (hk j)
  | add _ _ a b => exact a.add b

theorem null_sum {n : Type} [Fintype n] {x y : n → ℕ → C} (a : ∀ l, Bd (x l)) (b : ∀ l, Tendsto (y l) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ l, x l m * y l m) atTop (𝓝 0) := by
  simp only [← Asymptotics.isLittleO_one_iff C] at b ⊢
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (· =o[atTop] fun _ => (1 : C)) (fun _ _ => .add) (Asymptotics.isLittleO_zero ..)
    fun l _ => by simpa using (a l).mul_isLittleO (b l)

theorem Comp.Gauge.shift {u} (h : M.Gauge N T.π T.I χ u) (hχ : χ ∈ S.gen) (d : S.β → C) (z : ∀ b, ¬ S.Up b → d b = 0) :
    M.Gauge N T.π T.I χ (fun b => u b + d b • T.ϑ) ∧ ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ b g,
      T.μ (M.diff N T.π χ (fun b => u b + d b • T.ϑ) w b g) = T.μ (M.diff N T.π χ u w b g) - d b * red C (w b) g := by
  have e (w : S.V A) : M.diff N T.π χ (fun b => u b + d b • T.ϑ) w = M.diff N T.π χ u w - T.ϑ • N.m χ fun b => d b • w b := by
    rw [diff_apply, diff_apply, sub_sub, ← map_smul, ← map_add]; congr 2; ext b g; simp [add_mul]
  refine ⟨⟨fun b k => by simp [h.zero b k, z b k], fun w hw b g => e w ▸ sub_mem (h.mem w hw b g) (T.I.mul_mem_right _ T.ϑ_mem)⟩,
    fun w hw b g => ?_⟩
  simpa [e, mul_comm T.ϑ, T.small _ T.ϑ_mem, T.μ_ϑ] using
    congrFun (N.red_eq χ hχ (fun b => d b • w b) (fun b => Submodule.smul_of_tower_mem _ _ (hw b)) b) g

theorem Blocks.Laws.high (L : B.Laws) (h : χ₀ ∈ S.clean) (f : S.Flat b χ₀) {w} (k : P.Sec (S.Z b) w) : P.Sec (B.hi b) w :=
  k.mono (((eventually_clean h P).and (f.eventually P)).mono fun _ h => L.flat _ _ h.1 h.2)

def Basis.frame (x : S.Basis b χ₀) (L : B.Laws) (h : χ₀ ∈ S.clean) (f : S.Flat b χ₀) (le : ℱ ≤ P.ballZariskiNhds) (hs : P.Reg s) :
    B.Frame b P ℱ s (Fin (2 * S.a b.1)) :=
  ⟨x.κ, _, fun k => L.high h f (x.sec P k), fun l => (BallNeighbourhood.Form.proj (x.g l)).smul hs, fun l k =>
    ((x.dual P).filter_mono le).mono fun χ h => by simp [h]⟩

namespace Coll
variable (K : S.Coll i P)

def fil : Filter S.X := P.ballZariskiNhds ⊓ 𝓟 {χ | χ ∈ S.gen ∧ ∀ k, K.t k χ ≠ 0}
theorem le : K.fil ≤ P.ballZariskiNhds := inf_le_left
theorem ok : ∀ᶠ χ in K.fil, χ ∈ S.gen ∧ ∀ k, K.t k χ ≠ 0 := mem_inf_of_right (mem_principal_self _)
def τ (k : Fin (2 * S.a S.v + 1)) : germs P K.fil C := germ _ (K.reg_t k)
@[simp] theorem coe_τ (k) : (K.τ k : Germ K.fil C) = Germ.ofFun (K.t k) := rfl

theorem coords : Coords K.τ where
  unit k := isUnit_iff_exists_inv.2 ⟨Germ.ofFun fun χ => (K.t k χ)⁻¹, Germ.coe_eq.2 (K.ok.mono fun _ h => mul_inv_cancel₀ (h.2 k))⟩
  three := have := S.two_le S.v; ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp⟩
  reg s l hl x hx := by
    lift s to Finset (Fin (2 * S.a S.v + 1)) using s.toFinite
    obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hx
    choose f hf ef using fun k => (Function.update c l x k).2
    have el : (x : Germ K.fil C) = Germ.ofFun (f l) := by simpa using (ef l).symm
    have : (Germ.ofFun (f l * K.t l) : Germ K.fil C) = ∑ k ∈ s, Germ.ofFun (f k * K.t k) := by
      convert congrArg Subtype.val e.symm using 1
      · simp [el, mul_comm]
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun k hk => congrArg (· * Germ.ofFun (K.t k)) ((ef k).trans
        (by rw [Function.update_of_ne (by rintro rfl; exact hl hk)]))
    rw [germ_sum, Germ.coe_eq] at this
    obtain ⟨q, hq, e⟩ := K.regular s f hf l hl ((eventually_inf_principal.1 this).mono fun χ h a b => by simpa using h ⟨a, b⟩)
    refine (Submodule.mem_span_image_finset_iff_exists_fun' _).2 ⟨fun k => germ _ (hq k), Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum, el]
    exact (germ_sum s fun k => q k * K.t k).trans (Germ.coe_eq.2 (K.le (e.mono fun χ h => by simp [h])))

theorem dot {e : _ → germs P K.fil C} {f : _ → S.X → C} (h : ∀ j, (e j).1 = Germ.ofFun (f j)) :
    (K.τ ⬝ᵥ e).1 = Germ.ofFun fun χ => ∑ j, K.t j χ * f j χ := by
  simp only [dotProduct, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, h, coe_τ, ← Germ.coe_mul, germ_sum, Finset.sum_fn]; rfl

variable (h : S.Special i χ₀)
include h

theorem tendsto : Tendsto (S.seq χ₀) atTop K.fil :=
  tendsto_inf.2 ⟨tendsto_seq_zar P, tendsto_principal.2 ((seq_gen h.clean).and (eventually_all.2 K.seq))⟩

theorem null {x} (hx : x ∈ Ideal.span (Set.range K.τ)) {f : S.X → C} (e : x.1 = Germ.ofFun f) :
    Tendsto (fun n => f (S.seq χ₀ n)) atTop (𝓝 0) := by
  obtain ⟨c, rfl : c ⬝ᵥ K.τ = x⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  choose g hg eg using fun k => (c k).2
  rw [dotProduct_comm, K.dot fun k => (eg k).symm, Germ.coe_eq] at e
  refine .congr' (e.comp_tendsto (K.tendsto h)) ?_
  simpa [K.zero, Function.comp_def] using tendsto_reg (.sum .univ fun k _ => (K.reg_t k).mul (hg k))

variable (L : B.Laws) (hM : B.IsTest ι M) (hN : B.IsNat ι N) (E : Err M N T)
include L hM hN

def mat : Matrix (Fin (2 * S.a S.v + 1)) (Fin (2 * S.a S.v + 1)) (Germ K.fil C) :=
  .of fun j k => Germ.ofFun fun χ => K.α j χ (E.e χ (S.v, i) (S.v, i) (K.κ k χ))

omit h L hM hN in
theorem exists_koszul_reduction (k l) : ∃ w, P.Sec (S.Z (S.v, i)) w ∧ ∀ᶠ χ in K.fil, red C (w χ) = K.t l χ • K.κ k χ - K.t k χ • K.κ l χ ∧
    ∀ j, K.α j χ (red C (w χ)) = (if j = k then K.t l χ else 0) - if j = l then K.t k χ else 0 := by
  obtain ⟨w, a, b⟩ := K.koszul k l
  refine ⟨w, a, K.le ?_⟩
  filter_upwards [a.2, b, K.span] with χ a b c
  exact ⟨(c _ (red_mem a)).1.trans (by simp [b, sub_smul]), b⟩

theorem entries (l) : (∀ b ≠ (S.v, i), ∀ w, P.Sec (B.hi b) w → ∀ j ≠ l,
      (Germ.ofFun fun χ => K.α j χ (E.e χ b (S.v, i) (red C (w χ)))) ∈ away (K.τ l)) ∧
    ∀ k j, k ≠ l → j ≠ l → j ≠ k → K.mat E j ⬝ᵥ kz K.τ k l ∈ away (K.τ l) ∧
      K.mat E j ⬝ᵥ kz K.τ j l - K.mat E k ⬝ᵥ kz K.τ k l ∈ away (K.τ l) := by
  choose w hw ew using (K.exists_koszul_reduction · l)
  have := E.entries (c := (S.v, i)) (n := {k // k ≠ l})
    ⟨hM, hN, .inr ⟨i, h⟩, K.le, K.ok.mono fun _ h => h.1, K.reg_t l, K.ok.mono fun _ h => h.2 l⟩
    ⟨(w ·), (K.α ·), fun k => L.high h.clean (h.flat (.inl rfl)) (hw k), (K.reg_α ·), fun j k =>
      (ew k).mono fun χ e => by simp [e.2, j.2, Subtype.ext_iff]⟩ (by simp) fun b ne => by
      by_cases up : S.Up b
      · obtain ⟨u, j⟩ := b
        obtain rfl : u = S.v := up.1
        obtain ⟨w, g, a, b⟩ := L.rank i χ₀ h j up.2 (by simpa using ne) P
        exact ⟨w, _, a, fun k => (BallNeighbourhood.Form.proj (g k)).smul (K.reg_t l), fun _ _ => (b.filter_mono K.le).mono fun χ e => by simp [e]⟩
      · exact ⟨((exists_basis h.clean (h.ne ne)).some.frame L h.clean (h.flat (.inr up)) K.le (K.reg_t l)).comp
          (Fin.castLEEmb (by omega))⟩
  have e (j k) : K.mat E j ⬝ᵥ kz K.τ k l = Germ.ofFun fun χ => K.α j χ (E.e χ (S.v, i) (S.v, i) (red C (w k χ))) := by
    rw [dotProduct_koszul_vector]; exact Germ.coe_eq.2 ((ew k).mono fun χ e => by simp [e.1, mul_comm])
  simp only [e]
  exact ⟨fun b ne w hw j jl => this.1 b ne w hw ⟨j, jl⟩, fun k j kl jl jk => this.2 ⟨j, jl⟩ ⟨k, kl⟩ (by simpa)⟩

theorem off (ne : b ≠ (S.v, i)) {w} (hw : P.Sec (B.hi b) w) (j) :
    ∃ e : germs P K.fil C, e.1 = Germ.ofFun fun χ => K.α j χ (E.e χ b (S.v, i) (red C (w χ))) :=
  ⟨⟨_, K.coords.hartogs' j fun l e => (K.entries h L hM hN E l).1 b ne w hw j e.symm⟩, rfl⟩

omit h L hM hN in
theorem diag {ξ} (hξ : P.Form ξ)
    (d : ∀ᶠ χ in K.fil, ∀ k ∈ S.Z₀ (S.v, i) χ, ∑ l, K.t l χ * K.α l χ (E.e χ (S.v, i) (S.v, i) k) = ξ χ k) (k l) :
    (fun j => (K.τ j).1) ⬝ᵥ K.mat E *ᵥ kz K.τ k l = (fun j => (germ K.fil (hξ.reg (K.reg_κ j))).1) ⬝ᵥ kz K.τ k l := by
  obtain ⟨w, a, b⟩ := K.exists_koszul_reduction k l
  rw [dotProduct]
  simp only [Matrix.mulVec, dotProduct_koszul_vector, mat, Matrix.of_apply, coe_τ, germ, ← Germ.coe_mul, ← Germ.coe_sub, germ_sum, Germ.coe_eq]
  filter_upwards [K.le a.2, b, d] with χ a b d
  have := d _ (red_mem a)
  rw [b.1] at this
  simpa [mul_comm] using this

end Coll

namespace Comp.Std
variable (H : M.Std N T.π T.I) (L : B.Laws) (hM : B.IsTest ι M) (hN : B.IsNat ι N) (hU : S.IsRep U) (h : S.Special i χ₀)
include H L hM hN hU h

theorem obstruction (hρ : S.IsRep ρ) : (∀ k ∈ S.Z₀ (S.v, i) χ₀, ∃ e, S.Lifts i (S.obs ρ U T i i) χ₀ k e) ∧
    ∀ j ≠ i, ∀ (P : BallNeighbourhood χ₀) w, P.Sec (B.hi (S.v, j)) w → ∃ e, S.Lifts i (S.obs ρ U T i j) χ₀ (red C (w χ₀)) e := by
  obtain ⟨E⟩ := H.err
  refine ⟨fun k hk => ?_, fun j ne P w hw => ?_⟩
  · obtain ⟨K⟩ := h.exists_coll Classical.ofNonempty
    obtain ⟨ξ, hξ, a, b⟩ := K.obstruction _ _ (H.isExt hρ hU i i)
    have := (K.coords.diagonal _ _ (K.diag E hξ ((K.ok.and (K.le a)).mono fun χ x k hk => x.2 k hk _ (E.lifts hU x.1.1 hk i)))
      fun l => (K.entries h L hM hN E l).2).1
    have z (l) := tendsto_nhds_unique (tendsto_reg (hξ.reg (K.reg_κ l))) (K.null h (this l) rfl)
    exact b k hk (by rw [(BallNeighbourhood.self K.span k hk).1]; simp [z])
  obtain ⟨K⟩ := h.exists_coll P
  obtain ⟨ξ, hξ, a, b⟩ := K.obstruction _ _ (H.isExt hρ hU i j)
  choose e he using K.off h L hM hN E (by simpa) hw
  refine b _ (red_mem (B.hi_le _ _ (BallNeighbourhood.self hw.2))) (tendsto_nhds_unique (tendsto_reg (hξ.reg (reg_red hw)))
    (K.null h (x := K.τ ⬝ᵥ e) (f := fun χ => ξ χ (red C (w χ)))
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨e, dotProduct_comm ..⟩) ((K.dot he).trans (Germ.coe_eq.2 ?_))))
  filter_upwards [K.ok, K.le a, K.le hw.2] with χ x y z
  exact y _ (red_mem (B.hi_le _ _ z)) _ (E.lifts hU x.1 (red_mem (B.hi_le _ _ z)) i)

theorem vanish (z : ∀ g i j, S.obs ρ U T i j g = 0) : B.Vanish M N T i χ₀ := by
  obtain ⟨E⟩ := H.err
  intro k hk
  have off (b) (ne : b ≠ (S.v, i)) (g) : Tendsto (fun n => E.e (S.seq χ₀ n) b (S.v, i) (k n b) g) atTop (𝓝 0) := by
    obtain ⟨P, d, w, c, hw, hc, e⟩ : S.Spanned (B.hi b) χ₀ (k · b) := by
      by_cases up : S.Up b
      · obtain ⟨u, j⟩ := b
        obtain rfl : u = S.v := up.1
        exact hk.high j up.2 (by simpa using ne)
      obtain ⟨x⟩ := exists_basis h.clean (h.ne ne)
      have P : BallNeighbourhood χ₀ := Classical.ofNonempty
      exact ⟨P, _, x.κ, _, fun l => L.high h.clean (h.flat (.inr up)) (x.sec P l), fun l => hk.bd b (x.g l),
        (hk.mem.and ((tendsto_seq_zar P).eventually (x.span₀ P))).mono fun n h => h.2 _ (h.1 b)⟩
    refine (null_sum (y := fun l n => E.e (S.seq χ₀ n) b (S.v, i) (red C (w l (S.seq χ₀ n))) g) hc fun l => ?_).congr'
      (e.mono fun n e => by simp [show k n b = _ from e])
    obtain ⟨K⟩ := h.exists_coll P
    choose x hx using K.off h L hM hN E ne (hw l)
    have sp := (K.ok.and (K.le ((hw l).2.and K.span))).mono fun χ x => x.2.2 _ (E.mem hU z x.1.1 (red_mem (B.hi_le _ _ x.2.1)) i)
    have := K.coords.syzygy (Subtype.ext ((K.dot hx).trans (Germ.coe_eq.2 (sp.mono fun _ h => h.2))))
    exact (null_sum (fun j => (tendsto_reg (K.reg_κ j g)).isBigO_one C) fun j => K.null h (this j) (hx j)).congr'
      (((K.tendsto h).eventually sp).mono fun n e => by simpa [mul_comm] using (congrFun e.1 g).symm)
  obtain ⟨u, diag⟩ : ∃ u : S.X → C, ∀ g, Tendsto (fun n =>
      E.e (S.seq χ₀ n) (S.v, i) (S.v, i) (k n (S.v, i)) g - u (S.seq χ₀ n) * k n (S.v, i) g) atTop (𝓝 0) := by
    obtain ⟨K⟩ := h.exists_coll Classical.ofNonempty
    obtain ⟨u, v, β, hβ, e⟩ := (K.coords.diagonal _ _ (K.diag E .zero ((K.ok.and (K.le K.span)).mono fun χ x k hk =>
      (x.2 _ (E.mem hU z x.1.1 hk i)).2)) fun l => (K.entries h L hM hN E l).2).2 rfl
    choose o ho using fun x : Germ K.fil C => show ∃ f, x = Germ.ofFun f from x.inductionOn fun f => ⟨f, rfl⟩
    have e' (j l) : ∀ᶠ χ in K.fil, K.α j χ (E.e χ (S.v, i) (S.v, i) (K.κ l χ)) =
        o (β j l) χ + (if j = l then o u χ else 0) + o (v j) χ * K.t l χ := by
      have := e j l
      rw [ho (β j l), ho u, ho (v j)] at this
      split_ifs at this ⊢ <;> exact Germ.coe_eq.1 this
    refine ⟨o u, fun g => (null_sum (fun j => (tendsto_reg (K.reg_κ j g)).isBigO_one C) fun j =>
      null_sum (fun l => bd_form (K.reg_α l) (hk.bd (S.v, i))) fun l => K.null h (hβ j l) (ho _)).congr' ?_⟩
    filter_upwards [hk.mem, (K.tendsto h).eventually (K.ok.and ((eventually_all.2 fun j => eventually_all.2 (e' j)).and (K.le K.span)))]
      with n a ⟨b, c, d⟩
    specialize a (S.v, i)
    generalize S.seq χ₀ n = χ at *
    generalize k n (S.v, i) = x at *
    have f (j) : K.α j χ (E.e χ (S.v, i) (S.v, i) x) = ∑ l, K.α l χ x * o (β j l) χ + K.α j χ x * o u χ := by
      conv_lhs => rw [(d x a).1]
      simp [c, mul_add, Finset.sum_add_distrib, mul_left_comm _ (o (v j) χ), ← Finset.mul_sum, mul_comm (K.α _ χ x) (K.t _ χ), (d x a).2]
    rw [congrFun (d _ (E.mem hU z b.1 a i)).1 g, congrFun (d x a).1 g, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, f, smul_eq_mul]; ring
  have ok := (seq_gen h.clean).and hk.mem
  obtain ⟨w, hw⟩ := (ok.mono fun n x => Classical.skolem.1 fun b => exists_red x.1 (x.2 b)).choice
  have sh (n) (x : S.seq χ₀ n ∈ S.gen) := (E.gauge _ x).shift x (Pi.single (S.v, i) (u (S.seq χ₀ n)))
    fun b e => Pi.single_eq_of_ne (by rintro rfl; exact e ⟨rfl, h.up⟩) _
  refine ⟨w, _, (ok.and hw).mono fun n x => ⟨(sh n x.1.1).1, x.2⟩, fun g => ?_⟩
  have := (diag g).add (tendsto_finsetSum (Finset.univ.erase (S.v, i)) fun b e => off b (Finset.ne_of_mem_erase e) g)
  rw [Finset.sum_const_zero, add_zero] at this
  refine this.congr' ((ok.and hw).mono fun n x => ?_)
  beta_reduce
  rw [(sh n x.1.1).2 _ fun b => (x.2 b).1, E.sum x.1.1 fun b => (x.2 b).1]
  rw [(x.2 (S.v, i)).2]
  simp only [(x.2 _).2]; simp

end Comp.Std
end ArtinSoluble.L.Crys.Site
