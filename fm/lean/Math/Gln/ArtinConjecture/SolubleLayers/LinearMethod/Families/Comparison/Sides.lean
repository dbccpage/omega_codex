import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.SharpFamilies
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.LowerLevels

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyComparison
open IsLocalRing Filter Ultra Topology

variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {X₁ : Forms B W L₁ A₁} (j : A₁ →+* A) [IsLocalHom j]


theorem map_toCl {S T : Set (Place p)} (le : L₁ ≤ L) (h : S ⊆ T) (g : L₁.toSubgroup) :
    Cl.map (K := L.toSubgroup) le h (toCl _ T g) = toCl _ S ⟨g, le g.2⟩ := by
  rw [← cl_coe, ← cl_coe]; exact Cl.map_cl _ _ g.2

theorem tw_eq {S : Set (Place p)} (ν : Ch L) (η : Chars (Cl L.toSubgroup S) ℂ_[p]) : ν * tw 1 η = tw ν η := by simp only [tw, one_mul]

theorem tw_mul {S : Set (Place p)} (δ η : Chars (Cl L.toSubgroup S) ℂ_[p]) : tw ν (δ * η) = tw (tw ν δ) η := (mul_assoc ν (δ.comp _) (η.comp _)).symm

theorem tw_res {S T : Set (Place p)} (le : L₁ ≤ L) (h : S ⊆ T) (η : Chars (Cl L.toSubgroup S) ℂ_[p]) :
    tw (L := L₁) 1 (η.comp (Cl.map (K := L.toSubgroup) le h)) = Ch.res (tw 1 η) le :=
  ContinuousMonoidHom.ext fun g => congrArg (1 * η ·) (map_toCl le h g)

theorem tw_up {S T : Set (Place p)} (h : S ⊆ T) (η : Chars (Cl L.toSubgroup S) ℂ_[p]) : tw 1 (η.comp (Cl.map le_rfl h)) = tw 1 η := tw_res le_rfl h η

theorem ell_map [Fact (IsLevel L₁.toSubgroup T)] (le : L₁ ≤ L) (h : S ⊆ T) (g) :
    (edge B L S).ℓ (Cl.map (K := L.toSubgroup) le h g) = (edge B L₁ T).ℓ g := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
  rw [map_toCl le, B.edge_ℓ, B.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply]

theorem crit_mul {t} {δ η : Chars (Cl L.toSubgroup S) ℂ_[p]} (h : IsCrit B W t (tw ν δ)) (f : IsOfFinOrder η) : IsCrit B W t (tw ν (δ * η)) := by
  rw [tw_mul]; exact h.mul ((MonoidHom.mk' (fun η : Chars _ ℂ_[p] => η.comp (toCl L.toSubgroup S)) fun _ _ => rfl).isOfFinOrder f)

theorem crit_fin {t} {χ : Ch L} (h : IsCrit B W t χ) (f : IsOfFinOrder ν) : IsCrit B W t (ν * χ) := mul_comm χ ν ▸ h.mul f

theorem isCrit_of_isProbe {δ} {δ₀ : Ch L} (pr : IsCriticalTwistSequence B W δ δ₀) (t i) : IsCrit B W t (δ t i) :=
  let ⟨_, _, _, H⟩ := pr.alg; let ⟨χ, k, l, cr, _⟩ := H t i; ⟨χ, k, l, cr⟩

theorem tendsto_of_isProbe {δ : Bool → ℕ → Chars (Cl L.toSubgroup S) ℂ_[p]} {δ₀ : Chars (Cl L.toSubgroup S) ℂ_[p]}
    (pr : IsCriticalTwistSequence B W (fun t i => tw 1 (δ t i)) (tw 1 δ₀)) (t g) : Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g)) := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
  simpa [tw] using pr.lim t g

variable (B W) in
structure Keeps (W₁ : Basic) (r : Ch L → Ch L₁) : Prop where
  crit : ∀ t χ, IsCrit B W t χ → IsCrit B W₁ t (r χ)
  probe : ∀ δ δ₀, IsCriticalTwistSequence B W δ δ₀ → IsCriticalTwistSequence B W₁ (fun t i => r (δ t i)) (r δ₀)

theorem Keeps.of {W₁ : Basic} {r : Ch L → Ch L₁} (κ : GQ → ℤ) (s : GQ → GQ) (hs : ∀ t g, s g ∈ type B t ↔ g ∈ type B t)
    (bd : ∀ g, |κ g| ≤ W.top - W₁.top) (val : ∀ g, ∃ c h, ∀ χ, (r χ g : ℂ_[p]) = c * χ h)
    (up : ∀ χ χ' k, IsLift B χ χ' k → ∃ χ'', IsLift B (r χ) χ'' (κ + k ∘ s)) : Keeps B W W₁ r := by
  have cr {t k} (c : Crit B W t k) : Crit B W₁ t (κ + k ∘ s) :=
    ⟨fun g m => by dsimp; linarith [c.1 _ ((hs t g).2 m), abs_le.1 (bd g)], fun g m => by dsimp; linarith [c.2 _ (mt (hs t g).1 m), abs_le.1 (bd g)]⟩
  refine ⟨fun t χ ⟨_, _, l, c⟩ => (up _ _ _ l).imp fun _ l => ⟨_, l, cr c⟩, fun δ δ₀ ⟨lim, _, k₀, l₀, H⟩ =>
    ⟨fun t g => ?_, (up _ _ _ l₀).imp fun _ l => ⟨_, l, fun t i => ?_⟩⟩⟩
  · obtain ⟨c, h, e⟩ := val g
    simpa only [e] using (lim t h).const_mul c
  · obtain ⟨_, k, l, c, eq, d⟩ := H t i
    exact (up _ _ _ l).imp fun _ l => ⟨_, l, cr c, fun g m => congrArg (κ g + ·) (eq ((hs t g).2 m)), fun g => by simpa using d (s g)⟩

variable (V S) in
structure Side (x : A →+* Ultra ℂ_[p]) (P : Bool → (edge B L S).𝔸 A) (c : Bool → ℕ → Ch L → Ultra ℂ_[p])
    (R : (ℤ → ℂ_[p]) → Ch L → Ultra ℂ_[p] → Prop) : Prop where
  sharp : ∀ (δ : Bool → ℕ → Chars (Cl L.toSubgroup S) ℂ_[p]) (δ₀ : Chars (Cl L.toSubgroup S) ℂ_[p]),
    IsCriticalTwistSequence B W (fun t i => tw 1 (δ t i)) (tw 1 δ₀) → Sharp _ x V.z δ P fun t j χ => R (perAt (V.per t) j.factorial) (tw 1 χ)
  val : ∀ t (δ η : Chars (Cl L.toSubgroup S) ℂ_[p]), IsCrit B W t (tw 1 δ) → IsOfFinOrder η → (∀ d ∈ (edge B L S).D, η d = 1) →
    ∀ᶠ n : ℕ in atTop, ∀ χ, (edge B L S).θ V.z n.factorial * δ = χ →
      c t n (tw 1 χ) ≠ 0 ∧ R (V.per t) (tw 1 (χ * η)) (c t n (tw 1 χ) * valAt _ x (P t) (χ * η))

variable {x : A →+* Ultra ℂ_[p]} {P Q : Bool → (edge B L S).𝔸 A}

theorem crit_θ {t} {δ : Chars (Cl L.toSubgroup S) ℂ_[p]} (h : IsCrit B W t (tw ν δ)) (z n) : IsCrit B W t (tw ν ((edge B L S).θ z n * δ)) := by
  rw [mul_comm]; exact crit_mul h (Edge.isOfFinOrder_θ _ z n)

theorem Side.overAt {c R} (h : Side V S x P c R) (t) : OverAt _ x (P t) := let ⟨_, _, pr⟩ := exists_isCriticalTwistSequence B W L S; (h.sharp _ _ pr).overAt t

theorem Side.prod {I : Type} [Fintype I] [Nonempty I] {P : I → Bool → (edge B L S).𝔸 A} {c R : I → _} (h : ∀ i, Side V S x (P i) (c i) (R i)) :
    Side V S x (fun t => ∏ i, P i t) (fun t n χ => ∏ i, c i t n χ) fun per χ v => ∃ w : I → Ultra ℂ_[p], (∀ i, R i per χ (w i)) ∧ v = ∏ i, w i := by
  refine ⟨fun δ δ₀ pr => Sharp.prod (fun i => (h i).sharp δ δ₀ pr) (tendsto_of_isProbe pr), fun t δ η cr f d => ?_⟩
  have key (s : Finset I) (ne : s.Nonempty) : OverAt _ x (∏ i ∈ s, P i t) ∧
      ∀ᶠ χ in (edge B L S).near ℂ_[p], valAt _ x (∏ i ∈ s, P i t) χ = ∏ i ∈ s, valAt _ x (P i t) χ := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton i => simpa using (h i).overAt t
    | cons i s _ _ ih =>
      simp only [Finset.prod_cons]
      exact ⟨((h i).overAt t).mul ih.1, ((((h i).overAt t).valAt_mul ih.1).and ih.2).mono fun _ e => e.2 ▸ e.1⟩
  filter_upwards [eventually_all.2 fun i => (h i).val t δ η cr f d, near_fac V.z δ η (key _ Finset.univ_nonempty).2] with n a b χ e
  exact ⟨Finset.prod_ne_zero_iff.2 fun i _ => (a i χ e).1, _, fun i => (a i χ e).2, by rw [← e, b, Finset.prod_mul_distrib]⟩

theorem Side.map [Fact (IsLevel L₁.toSubgroup T)] (y : Pt p A) {φ} (k : (edge B L₁ T).IsHom (edge B L S) φ)
    (hℓ : ∀ g, (edge B L S).ℓ (φ g) = (edge B L₁ T).ℓ g) {r : Ch L → Ch L₁} (hr : Keeps B W W r)
    (e : ∀ χ : Chars (Cl L.toSubgroup S) ℂ_[p], tw 1 (χ.comp φ) = r (tw 1 χ)) {P : Bool → (edge B L₁ T).𝔸 A₁} {c R} (h : Side V T (y.x.comp j) P c R) :
    Side V S y.x (fun t => Edge.map k j (P t)) (fun t n χ => c t n (r χ)) fun per χ => R per (r χ) := by
  constructor <;> simp only [← e]
  · exact fun δ δ₀ pr => Sharp.map y j k hℓ (h.sharp _ (δ₀.comp φ) (by simpa only [e] using hr.probe _ _ pr)) (tendsto_of_isProbe pr)
  intro t δ η cr f d
  filter_upwards [h.val t (δ.comp φ) (η.comp φ) (e δ ▸ hr.crit _ _ cr) ((Chars.pull φ).isOfFinOrder f) fun g m => d _ (k.mem g m),
    near_fac V.z δ η (y.valAt_map j k (h.overAt t))] with n a b χ e
  rw [e] at b
  rw [b]; exact a (χ.comp φ) (by rw [← (edge B L₁ T).θ_comp hℓ, ← e]; rfl)

theorem Side.down [Fact (IsLevel L₁.toSubgroup S)] (y : Pt p A) (le : L₁ ≤ L) {P : Bool → (edge B L₁ S).𝔸 A₁} {c R} (h : Side V S (y.x.comp j) P c R) :
    Side V S y.x (fun t => down B le (subset_refl S) j (P t)) (fun t n χ => c t n (Ch.res χ le)) fun per χ => R per (Ch.res χ le) :=
  h.map j y _ (ell_map le _) (r := (Ch.res · le)) (.of 0 id (fun _ _ => .rfl) (by simp) (fun g => ⟨1, ⟨g, le g.2⟩, fun _ => (one_mul _).symm⟩)
    fun _ χ _ l => ⟨χ, by rw [zero_add]; exact l.res le⟩) (tw_res le _)

theorem Side.twist {W₁} {V₁ : Values B W₁} (per : V₁.per = V.per) (z : V₁.z = V.z) (ψ : Cl L.toSubgroup S →* Aˣ) (hψ) (ξ : Chars (Cl L.toSubgroup S) ℂ_[p])
    (e : ∀ g, x (ψ g) = algebraMap ℂ_[p] _ (ξ g)) (hξ : tw 1 ξ = ν) (hr : Keeps B W W₁ (ν * ·)) {c R} (h : Side V₁ S x P c R) :
    Side V S x (fun t => (edge B L S).twist ψ hψ (P t)) (fun t n χ => c t n (ν * χ)) fun per χ => R per (ν * χ) := by
  have q (χ) : tw 1 (ξ * χ) = ν * tw 1 χ := by rw [tw_mul, hξ, tw_eq]
  constructor <;> simp only [← q, ← per, ← z]
  · exact fun δ δ₀ pr => Sharp.twist ψ hψ ξ e (h.sharp _ (ξ * δ₀) (by simpa only [q] using hr.probe _ _ pr)) (tendsto_of_isProbe pr)
  intro t δ η cr f d
  filter_upwards [h.val t (ξ * δ) η (q δ ▸ hr.crit _ _ cr) f d, near_fac V₁.z δ η ((h.overAt t).valAt_twist ψ hψ ξ e)] with n a b χ e
  rw [e] at b
  rw [b, ← mul_assoc ξ]; exact a _ (by rw [mul_left_comm, e])

variable (V S x P Q) in
def Same (c d : Bool → ℕ → Ch L → Ultra ℂ_[p]) : Prop :=
  ∃ R R', Side V S x P c R ∧ Side V S x Q d R' ∧ ∀ per t χ v v', IsCrit B W t χ → R per χ v → R' per χ v' → v = v'

theorem Same.symm {c d} : Same V S x P Q c d → Same V S x Q P d c :=
  fun ⟨R, R', a, b, e⟩ => ⟨R', R, b, a, fun _ _ _ _ _ c a b => (e _ _ _ _ _ c b a).symm⟩

theorem Same.ratio {c d t δ} (h : Same V S x P Q c d) (cr : IsCrit B W t (tw 1 δ)) :
    Ratio _ x V.z δ (P t) (Q t) fun n χ => c t n (tw 1 χ) / d t n (tw 1 χ) := by
  obtain ⟨R, R', a, b, e⟩ := h
  refine ⟨a.overAt t, b.overAt t, fun ξ η g f d => ?_⟩
  filter_upwards [a.val t _ η (crit_mul cr g) f d, b.val t _ η (crit_mul cr g) f d] with n a b
  rw [div_mul_eq_mul_div, e _ t _ _ _ (crit_mul (crit_θ (crit_mul cr g) _ _) f) (a _ rfl).2 (b _ rfl).2, mul_div_cancel_left₀ _ (b _ rfl).1]

theorem sim (prim : ∀ t, (P t).Primitive) (h : Dense fun x => ∃ c d, Same V S x P Q c d) : Sim _ P Q :=
  let ⟨_, _, pr⟩ := exists_isCriticalTwistSequence B W L S
  lemma4 (tendsto_of_isProbe pr) prim (h.mono fun _ ⟨_, _, _, _, a, b, e⟩ =>
    ⟨_, _, a.sharp _ _ pr, b.sharp _ _ pr, fun t _ i _ _ _ f => e _ t _ _ _ (crit_mul (isCrit_of_isProbe pr t i) f)⟩)

theorem two [Fact (IsLevel L.toSubgroup T)] (V : Values B W) (le : S ⊆ T) {F F' : Bool → (edge B L T).𝔸 A}
    (prim : (∀ t, (F t).Primitive) ∨ ∀ t, (F' t).Primitive) (h : Dense fun x => ∃ c d, Same V S x P Q c d ∧ Same V T x F F' c d) :
    Sim _ P Q ∧ ∀ t, ∃ u, F t * u = F' t ∧ P t * down B le_rfl le (.id A) u = Q t := by
  obtain ⟨b, u, hu, e⟩ : Sim _ F F' := prim.elim (sim (V := V) · (h.mono fun _ ⟨c, d, s⟩ => ⟨c, d, s.2⟩)) fun q =>
    (sim (V := V) q (h.mono fun _ ⟨c, d, s⟩ => ⟨d, c, s.2.symm⟩)).symm
  obtain ⟨δ, _, pr⟩ := exists_isCriticalTwistSequence B W L S
  have low (t) : Q t = down B le_rfl le (.id A) ((edge B L T).ofD A (b t)) * P t := eq_of_dense (h.mono fun x ⟨c, d, s, s'⟩ => by
    have r := s'.ratio (t := t) (δ := (δ t 0).comp (Cl.map le_rfl le)) (by rw [tw_up]; exact isCrit_of_isProbe pr t 0)
    rw [e] at r
    exact r.lower _ (ell_map le_rfl le) (prim.elim (· t) fun q => ((edge B L T).primitive_mul.1 (e t ▸ q t)).2)
      (by simpa only [tw_up] using s.ratio (isCrit_of_isProbe pr t 0)))
  refine ⟨?_, fun t => ⟨_, (mul_comm _ _).trans (e t).symm, (mul_comm _ _).trans (low t).symm⟩⟩
  obtain ⟨b', u', hu', e'⟩ := Sim.map (P := fun _ => 1) ⟨b, u, hu, fun _ => rfl⟩ (isHom_map B (le_refl L) le) (.id A)
  simp only [map_one, mul_one] at e'
  exact ⟨b', u', hu', fun t => e' t ▸ low t⟩

end ArtinSoluble.L.Fam.FamilyComparison
