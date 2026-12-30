import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.DimensionShift
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.TopHomology
noncomputable section
open scoped Classical
open Function Filter Topology MulAction
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn
variable {Γ I J Y 𝒜 k W : Type} [Group Γ] [MulAction Γ 𝒜] [Field k] [TopologicalSpace Y] [MulAction Γ Y] [MulAction Γ J] [AddCommGroup W] [Module k W]
  {𝔉 : Fib Γ I} {D : ℕ} {ℓ : Y → 𝒜} {Z : J → Set Y} {θ : List J → List I → k} {fu : List 𝒜 → List I → ℤ}

theorem Over.sup (h : Over 𝔉 ℓ) {B : Type} {n : ℕ} {z : B → Y → List I → k} (t : Tm 𝔉 ℓ n z) (w : List I → Y → W)
    (l : ∀ σ y, w σ y ≠ 0 → ∃ b, z b y σ ≠ 0) : Sup 𝔉 ⊤ n w ∧ ∀ σ, (ℓ '' support (w σ)).Finite := by
  have v := h.valid
  obtain ⟨T, f, hT⟩ := t.fin
  have l' {σ} (e : w σ ≠ 0) := (ne_iff.1 e).imp (l σ)
  refine ⟨⟨fun σ e => ?_, f.toFinset.image Prod.fst, fun σ e => ?_⟩, fun σ => ?_⟩
  · obtain ⟨y, b, e⟩ := l' e
    obtain ⟨-, a, c⟩ := t.supp _ _ _ e
    exact ⟨by omega, h.ok _, a⟩
  · obtain ⟨y, b, e⟩ := l' e
    obtain ⟨x, m, γ, rfl, -⟩ := hT _ _ _ e
    exact ⟨γ⁻¹, trivial, Finset.mem_image.2 ⟨x, by simpa, (inv_mv v ..).symm⟩⟩
  · obtain rfl | ne := eq_or_ne σ []
    · exact (Set.finite_empty.subset fun y e => by simpa [t.nil] using l [] y e).image _
    refine (f.biUnion fun x _ => (finite_mv v ne x.1).image (·⁻¹ • x.2)).subset ?_
    rintro _ ⟨y, e, rfl⟩
    obtain ⟨x, m, γ, rfl, q⟩ := hT _ _ _ (l _ _ e).choose_spec
    exact Set.mem_biUnion m ⟨γ⁻¹, by simp [inv_mv v, -List.map_map], by simpa⟩

theorem Over.tm (h : Over 𝔉 ℓ) {B : Type} {n : ℕ} {w : List I → Y → W} (s : Sup 𝔉 ⊤ (n + 1) w) (f : ∀ σ, (ℓ '' support (w σ)).Finite)
    (i : ∀ γ σ y, w (List.map (𝔉.act γ) σ) (γ • y) = 0 → w σ y = 0) (z : B → Y → List I → k) (l : ∀ b y σ, w σ y = 0 → z b y σ = 0)
    (lc : ∀ b σ, IsLocallyConstant (z b · σ)) : Tm 𝔉 ℓ (n + 1) z := by
  obtain ⟨T, hT⟩ := s.fin
  have l' {b y σ} (e : z b y σ ≠ 0) : w σ ≠ 0 := fun q => e (l _ _ _ (congrFun q y))
  refine ⟨fun b y σ e => ?_, lc, _, T.finite_toSet.prod (T.finite_toSet.biUnion fun σ _ => f σ), fun b y σ e => ?_⟩
  · obtain ⟨a, -, c⟩ := s.supp _ (l' e)
    exact ⟨by rintro rfl; simp at a, c, by omega⟩
  · obtain ⟨γ, -, m⟩ := hT _ (l' e)
    exact .of_mv h.valid (γ := γ) (.of_mem h.valid ⟨m, Set.mem_biUnion m ⟨γ • y, fun q => e (l _ _ _ (i _ _ _ q)), h.ℓ_smul ..⟩⟩)

theorem Over.high (h : Over 𝔉 ℓ) (F : 𝔉.IsFund D (toPermHom Γ 𝒜) .univ fu) (n) (l : n > (D + 1 : ℤ)) (z : List Γ → Y → List I → k) (t : Tm 𝔉 ℓ n z)
    (i : Inv 𝔉.act z) (cl : ∀ s y σ, del 𝔉 (z s y) σ = 0) (co : ∀ s y σ, cob (z · y σ) s = 0) :
    ∃ w, Tm 𝔉 ℓ (n + 1) w ∧ Inv 𝔉.act w ∧ (∀ s y σ, del 𝔉 (w s y) σ = z s y σ) ∧ ∀ s y σ, cob (w · y σ) s = 0 := by
  have v := h.valid
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation k Γ (Y → List Γ → k), ∀ γ φ, ρ γ φ = fun y s => φ (γ⁻¹ • y) (s.map (γ⁻¹ * ·)) :=
    ⟨⟨⟨fun γ => ⟨⟨fun φ y s => φ (γ⁻¹ • y) (s.map (γ⁻¹ * ·)), fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩,
      fun _ _ => by ext; simp [mul_smul, comp_def, mul_assoc]⟩, fun _ _ => rfl⟩
  let S : Submodule k (Y → List Γ → k) :=
    { carrier := {φ | (∀ s, IsLocallyConstant (φ · s)) ∧ (∀ y s, cob (fun s => φ y s) s = 0) ∧ (ℓ '' support φ).Finite}
      zero_mem' := ⟨fun _ => .const 0, by simp, by simp⟩
      add_mem' a b := ⟨fun s => (a.1 s).add (b.1 s), by simp [cob_add, a.2.1, b.2.1],
        (a.2.2.union b.2.2).subset (Set.image_union .. ▸ Set.image_mono (support_add _ _))⟩
      smul_mem' r φ a := ⟨fun s => (a.1 s).comp (r * ·), by simp [cob_mul, a.2.1], a.2.2.subset (Set.image_mono (support_const_smul_subset _ _))⟩ }
  have so : IsSoft (toPermHom Γ 𝒜) .univ ρ (toPermHom Γ Y) S ℓ := by
    refine ⟨fun γ y => ⟨.funCongrLeft k k (Equiv.listEquivOfEquiv (.mulLeft γ⁻¹)), fun φ => by simp [hρ]; rfl⟩, fun γ φ m => ?_,
      fun _ _ y _ => ⟨trivial, fun γ => h.ℓ_smul γ y⟩, fun φ m a => ⟨fun s => ?_, fun y s => ?_, m.2.2.subset (Set.image_mono (by simp))⟩, fun _ m => m.2.2⟩
    · rw [hρ]
      refine ⟨fun s => (m.1 _).comp_continuous (h.cont _), fun y s => (cob_map ..).symm.trans (m.2.1 ..), (m.2.2.image (γ • ·)).subset ?_⟩
      rintro _ ⟨y, e, rfl⟩
      exact ⟨_, ⟨γ⁻¹ • y, fun q => e (by ext; simp [q]), rfl⟩, by simp [h.ℓ_smul]⟩
    · simpa [Set.indicator_apply, ite_apply] using h.lc.comp₂ (m.1 s) fun b x => if b = a then x else 0
    · by_cases e : ℓ y = a <;> simp [e, m.2.1]
  let ev (y s) : (Y → List Γ → k) →+ k := .mk' (· y s) fun _ _ => rfl
  obtain ⟨su, fin⟩ := h.sup (n := n + 1) t (fun σ y s => z s y σ) fun _ _ => ne_iff.1
  obtain ⟨w, c, e⟩ := (exactAt_iff v so.stable).1 (F.exactAt so (n := n) (by omega)) _
    ⟨su, fun σ => ⟨(t.lc · σ), fun _ _ => co .., fin σ⟩, fun γ σ => by ext y s; simpa [hρ, comp_def] using i γ (s.map (γ⁻¹ * ·)) (γ⁻¹ • y) σ⟩
    fun σ => by ext y s; exact ((su.lf v).del_map (ev y s) σ).symm.trans (cl s y σ)
  have iw : Inv 𝔉.act fun s y σ => w σ y s := fun γ s y σ => by simp [c.eqv, hρ, comp_def]
  exact ⟨_, h.tm c.sup (fun σ => (c.mem σ).2.2) (fun γ σ y q => funext fun s => (iw γ s y σ).symm.trans (congrFun q _)) _ (fun s _ _ q => congrFun q s)
    fun s σ => (c.mem σ).1 s, iw, fun s y σ => ((c.sup.lf v).del_map (ev y s) σ).trans (congrArg _ (e σ).symm), fun s y σ => (c.mem σ).2.1 y s⟩

variable (Γ) in
structure IsCech (f : List J → Y → k) : Prop where
  nil : ∀ y, f [] y = 0
  lc : ∀ τ, IsLocallyConstant (f τ)
  inv : ∀ (γ : Γ) τ y, f (List.map (γ • ·) τ) (γ • y) = f τ y

variable {ρ : Representation k Γ (Y → k)} {S : Submodule k (Y → k)} (h : Hyp 𝔉 D ℓ Z θ) (hρ : ∀ γ φ y, ρ γ φ y = φ (γ⁻¹ • y))
  (hS : ∀ φ, φ ∈ S ↔ IsLocallyConstant φ ∧ (ℓ '' support φ).Finite) (st : ∀ γ, ∀ φ ∈ S, ρ γ φ ∈ S)
include h hρ hS st

omit st in
theorem Hyp.tm' {n w} (c : IsCh 𝔉 ρ S (n + 1) w) {B : Type} (r : B → k) : Tm 𝔉 ℓ (n + 1) fun b y σ => r b * w σ y :=
  h.tm c.sup (fun σ => ((hS _).1 (c.mem σ)).2) (by simp [c.eqv, hρ]) _ (by simp +contextual) fun b σ => ((hS _).1 (c.mem σ)).1.comp (r b * ·)

theorem Hyp.eq_pair (τ y) (Θ : (𝔉.sys (fun γ => ρ γ) S).Ch →+ k)
    (hΘ : ∀ σ, ∀ φ ∈ S, Θ (Sys.of _ σ φ) = ∑ᶠ γ, θ τ (σ.map (𝔉.act γ)) * φ (γ⁻¹ • y)) (x) : Θ x = pair (θ τ) (co 𝔉 ρ S x · y) := by
  have v := h.valid
  have tm (x) : (co 𝔉 ρ S x · y) ∈ tame 𝔉 (ℓ y) := by
    induction x using Sys.Ch.ind with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | of σ φ m =>
      obtain _ | ⟨i, σ⟩ := σ
      · rw [Sys.of_nil, map_zero]; exact zero_mem _
      obtain ⟨z, c, e⟩ := exists_isEquivariantChain_chainOfFun_eq v st (Sys.of_mem (s := i :: σ) (a := φ) (n := σ.length) (by simp))
      rw [← e, c.mixed.funOfChain_chainOfFun v]
      simpa using (h.tm' hρ hS c id).mem 1 y
  induction x using Sys.Ch.ind with
  | add _ _ a b =>
    simp only [map_add, a, b, pair, Pi.add_apply, mul_add]
    exact (finsum_add_distrib (pair_finite (h.thin τ) (tm _)) (pair_finite (h.thin τ) (tm _))).symm
  | of σ φ m =>
    by_cases c : Cell 𝔉 σ
    · rw [hΘ _ _ (mem_sub.1 m).1, co_of v m, pair, eq_comm, ← finsum_mem_univ,
        finsum_mem_inter_support_eq' _ _ (Set.range fun γ => σ.map (𝔉.act γ)), finsum_mem_range (mv_free v c.1)]
      · simp [gen_mv v, c, hρ]
      · exact fun t e => iff_of_true trivial (by_contra fun n => e (by simp [gen_off n]))
    · rw [Sys.of_eq_zero (by have := h.ok σ; rw [mem_null]; unfold Cell at c; tauto)]; simp

theorem Hyp.exact (F : 𝔉.IsFund D (toPermHom Γ 𝒜) .univ fu) (Θ : List J → Y → (𝔉.sys (fun γ => ρ γ) S).Ch →+ k)
    (hΘ : ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → ∀ σ, ∀ φ ∈ S, Θ τ y (Sys.of _ σ φ) = ∑ᶠ γ, θ τ (σ.map (𝔉.act γ)) * φ (γ⁻¹ • y))
    {n : ℤ} {x} (m : x ∈ DifferentialGrading.X n) (cl : d x = 0) {f : List J → Y → k} (hf : IsCech Γ f)
    (e : ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + τ.length = D + 1 → Θ τ y x = cob (f · y) τ) :
    ∃ w ∈ DifferentialGrading.X (n + 1), ∃ g, IsCech Γ g ∧ d w = x ∧ ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + τ.length = D → Θ τ y w - cob (g · y) τ = f τ y := by
  have v := h.valid
  obtain ⟨o, o1, om, oc⟩ : ∃ o : List Γ → k, (∀ γ, o [γ] = 1) ∧ (∀ γ s, o (List.map (γ * ·) s) = o s) ∧ ∀ r s, cob (fun s => o s * r) s = 0 := by
    refine ⟨fun s => if s.length = 1 then 1 else 0, by simp, by simp, fun r s => ?_⟩
    rcases s with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [cob_cons]
  have dco (x σ y) : del 𝔉 (fun σ => co 𝔉 ρ S x σ y) σ = co 𝔉 ρ S (d x) σ y := by rw [co_d v st, (lf_of_finite_support_mod_act v (mixed_co v st x).fin).del_apply]
  have t : Tm 𝔉 ℓ (n + 1) fun s y σ => o s * co 𝔉 ρ S x σ y := by
    obtain l | l := lt_or_ge n 0
    · rw [(valid_sys v st).isDifferentialGraded₂.neg n l, AddSubgroup.mem_bot] at m
      simpa [m] using Tm.zero
    lift n to ℕ using l
    obtain ⟨z, c, rfl⟩ := exists_isEquivariantChain_chainOfFun_eq v st m
    rw [c.mixed.funOfChain_chainOfFun v]; exact h.tm' hρ hS c o
  obtain ⟨w, g, r, iw, ig, cw, cg⟩ := h.shift (f := fun s y τ => o s * f τ y) (h.high F)
    ⟨t, ⟨by simp [hf.nil], fun s τ => (hf.lc τ).comp (o s * ·)⟩, by simp [del_mul, dco, cl], fun s y τ m l => by
      rw [pair_mul, cob_mul, ← h.eq_pair hρ hS st τ y _ (hΘ τ y m), e τ y m (by omega), sub_self]⟩
    (fun γ s y σ => by simp [om, (mixed_co v st x).eqv, hρ]) (fun γ s y τ => by simp [om, hf.inv]) (fun _ _ _ => oc ..) fun _ _ _ => oc ..
  have inv {L : Type} {act : Γ → L → L} {w : List Γ → Y → List L → k} (i : Inv act w) (c : ∀ s y σ, cob (w · y σ) s = 0) (γ σ y) :
      w [1] (γ • y) (List.map (act γ) σ) = w [1] y σ := by
    rw [← i γ [1] y σ]; simpa [cob_cons, sub_eq_zero] using c [γ, 1] (γ • y) (σ.map (act γ))
  obtain ⟨u, mu, hu⟩ : ∃ u ∈ DifferentialGrading.X (n + 1), ∀ σ y, co 𝔉 ρ S u σ y = w [1] y σ := by
    have t := r.tm
    generalize n + 1 = n at t
    obtain l | l := lt_or_ge n 0
    · refine ⟨0, zero_mem _, fun σ y => by_contra fun e => ?_⟩
      obtain ⟨a, -, c⟩ := t.supp [1] y σ (by simpa [eq_comm] using e)
      have := List.length_pos_iff.2 a; omega
    lift n to ℕ using l
    obtain ⟨su, fin⟩ := h.sup (n := n + 1) t (fun σ y => w [1] y σ) fun _ _ e => ⟨_, e⟩
    have c : IsCh 𝔉 ρ S (n + 1) _ := ⟨su, fun σ => (hS _).2 ⟨t.lc _ σ, fin σ⟩, fun γ σ => funext fun y => by simpa [hρ] using inv iw cw γ σ (γ⁻¹ • y)⟩
    exact ⟨_, c.deg, by simp [c.mixed.funOfChain_chainOfFun v]⟩
  refine ⟨u, mu, fun τ y => g [1] y τ, ⟨r.lc.nil _, r.lc.lc _, inv ig cg⟩, co_inj v st ?_, fun τ y m l => ?_⟩
  · ext σ y; simp [← dco, hu, r.left, o1]
  · simpa [h.eq_pair hρ hS st τ y _ (hΘ τ y m), hu, o1] using r.right [1] y τ m (by omega)

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
