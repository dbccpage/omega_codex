import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted.AsaiTensorInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Main.Top

theorem reps_id {Y : Type} (T : Finset Y) (φ : Y → Y) (h : ∀ y, φ y = y) : Reps φ T T :=
  ⟨subset_rfl, fun x hx => ⟨x, ⟨hx, 0, rfl⟩, fun y ⟨_, k, e⟩ => (Function.iterate_fixed (h y) k).symm.trans e⟩⟩

section
variable {Γ X : Type} [Group Γ] [Fintype X] [MulAction Γ X] {n m : ℕ}
def TensorTraceFormula (r : CompactLGroup Γ (fun _ : Unit => X) (fun _ => n) →* UnitaryMatrixGroup₂ m) : Prop :=
  ∀ (G : CompactLGroup Γ (fun _ : Unit => X) fun _ => n) (T : Finset X), Reps (G.right • ·) Set.univ T → (r G).val.trace = ∏ y ∈ T, cycleEntryTrace G () y (minimalPeriod (G.right • ·) y)

theorem TensorTraceFormula.carry {r : CompactLGroup Γ (fun _ : Unit => X) (fun _ => n) →* UnitaryMatrixGroup₂ m} (hr : TensorTraceFormula r) (G : CompactLGroup Γ (fun _ : Unit => X) fun _ => n) {Y : Type} (φ : Y → Y) (u : X → Y)
    (inj : Function.Injective u) (A : Set Y) (hA : ∀ t, t ∈ A ↔ ∃ x, u x = t) (h : ∀ x, u (G.right • x) = φ (u x)) (T : Finset Y) (hT : Reps φ A T)
    (F : Y → ℕ → ℂ) (hF : ∀ x k, G.right ^ k • x = x → cycleEntryTrace G () x k = F (u x) k) : (r G).val.trace = ∏ t ∈ T, F t (minimalPeriod φ t) := by
  have it : ∀ k x, φ^[k] (u x) = u ((G.right • ·)^[k] x) := fun k x => ((Function.Semiconj.iterate_right (f := u) (ga := (G.right • ·)) (gb := φ) h k) x).symm
  rw [hr G (Finset.univ.filter fun x => u x ∈ T) ⟨Set.subset_univ _, fun x _ => ?_⟩]
  · refine Finset.prod_bij (fun x _ => u x) (fun x hx => (Finset.mem_filter.1 hx).2) (fun _ _ _ _ e => inj e) (fun t ht => ?_) fun x _ => ?_
    · obtain ⟨x, rfl⟩ := (hA t).1 (hT.1 ht)
      exact ⟨x, by simpa using ht, rfl⟩
    · rw [hF x _ (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl)]
      congr 1
      refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, it, inj.eq_iff]
  · obtain ⟨t, ⟨ht, k, e⟩, uq⟩ := hT.2 (u x) ((hA _).2 ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (hA t).1 (hT.1 ht)
    exact ⟨y, ⟨by simpa using ht, k, inj (it k y ▸ e)⟩, fun z ⟨hz, j, e⟩ => inj (uq _ ⟨(Finset.mem_filter.1 hz).2, j, (it j z).trans (congrArg u e)⟩)⟩

theorem cy_inl_eq_trace_pow (U : CompactFormOfDual (fun _ : Unit => X) fun _ => n) (x : X) (k : ℕ) : cycleEntryTrace (inl U : CompactLGroup Γ (fun _ : Unit => X) fun _ => n) () x k = (U () x ^ k).val.trace := by
  rw [cycleEntryTrace, ← map_pow]; rfl
end

theorem trace_eq {d : ℕ} (U : UnitaryMatrixGroup₂ d) : U.val.trace = U.val.charpoly.roots.sum := by simpa using (uni_pow U 1).symm

variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] [Algebra K E] {m : ℕ}

theorem placeNorm_eq_pow_inertiaDeg (w : Pl E) : 0 < w.asIdeal.inertiaDeg (𝓞 K) ∧ placeAbsNorm₂ w = placeAbsNorm₂ (w.under (𝓞 K)) ^ w.asIdeal.inertiaDeg (𝓞 K) :=
  ⟨((numberFieldPlaces_aux_holds K E).2.2 w).1, by have := ((numberFieldPlaces_aux_holds K E).2.2 w).2; unfold q at this; exact_mod_cast this⟩
theorem zero_lt_placeNorm (v : Pl K) : 0 < placeAbsNorm₂ v := Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

@[reducible] def one {X : Type} [Fintype X] [MulAction Gal(N/K) X] (em : X → E →+* N) (equi : ∀ (σ : Gal(N/K)) x y, em (σ • x) y = σ (em x y))
    {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) : Datum K N :=
  { ι := Unit, E := fun _ => E, X := fun _ => X, em := fun _ => em, embeddingEquivariant := fun _ => equi, f := fun _ => f, δ := fun _ => δ, has := fun _ => h }

scoped instance act : MulAction Gal(N/K) (E →ₐ[K] N) where
  smul σ x := σ.toAlgHom.comp x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable (K N) in
@[reducible] def dat {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) : Datum K N := one (X := E →ₐ[K] N) (fun x => x.toRingHom) (fun _ _ _ => rfl) h

variable (K N E) in
def Ext : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : K →+* Ω), ∃ u : N →+* Ω, u.comp (algebraMap K N) = t ∧
      ∀ t' : E →+* Ω, t'.comp (algebraMap K E) = t ↔ ∃ x : E →ₐ[K] N, u.comp x.toRingHom = t'
variable (K N E) in
def Cyc : Prop := ∀ Q : Pl N, (∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → w.asIdeal.ramificationIdx (𝓞 K) = 1) →
      (∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → Nat.card {x : E →ₐ[K] N // below x.toRingHom Q = w} = w.asIdeal.inertiaDeg (𝓞 K)) ∧
      ∀ x : E →ₐ[K] N, (below x.toRingHom Q).under (𝓞 K) = Q.under (𝓞 K) ∧ ∀ (σ : Gal(N/K)) (j : ℕ), IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ →
        below (σ • x).toRingHom Q = below x.toRingHom Q ∧ (σ • x = x ↔ (below x.toRingHom Q).asIdeal.inertiaDeg (𝓞 K) ∣ j)

theorem comp_inj {Ω : Type} [Field Ω] (u : N →+* Ω) : Function.Injective fun x : E →ₐ[K] N => u.comp x.toRingHom :=
  fun _ _ e => AlgHom.ext fun y => u.injective (RingHom.congr_fun e y)

variable {f : RealIsobaricSum E} {δ : Sys E} (h : Has f δ) {r : CompactLGroup Gal(N/K) (fun _ : Unit => E →ₐ[K] N) (fun _ => f.rank) →* UnitaryMatrixGroup₂ m} {Y : RealIsobaricSum K} {γ : Sys K}

theorem loc (hr : TensorTraceFormula r) (ex : Ext K N E) {R : Family} (e : (dat K N h).Exact R r γ) (p : Nat.Primes) (t : K →+* PadicAlgCl p) (g : LG p) (hg : g ∈ CompletionLanglandsSubgroup t)
    (T : Finset (E →+* PadicAlgCl p)) (hT : Reps (weilActionOnEmbeddings g) {t' | t'.comp (algebraMap K E) = t} T) : R t γ g = ∏ t' ∈ T, R t' δ (g ^ minimalPeriod (weilActionOnEmbeddings g) t') := by
  obtain ⟨u, rfl, hu⟩ := ex _ t
  obtain ⟨⟨l, hl⟩, e⟩ := e p u
  have v := hl ⟨g, hg⟩
  exact (e g _ v).trans <| hr.carry _ (weilActionOnEmbeddings g) _ (comp_inj u) _ hu (fun x => RingHom.ext fun y => v.1 (x y)) T hT (fun t' k => R t' δ (g ^ k)) (v.2 ())

theorem inf (hr : TensorTraceFormula r) (ex : Ext K N E) (e : (dat K N h).Infty r γ) (l l') (hl : HasIsobaricInfinitesimalCharacter₂ δ l) (hl' : HasIsobaricInfinitesimalCharacter₂ γ l') (τ : K →+* ℂ) (ζ : ℂ) :
    tx (l' τ) ζ = ∏ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, tx (l τ') ζ := by
  obtain ⟨u, rfl, hu⟩ := ex _ τ
  obtain ⟨U, hU, e⟩ := e (fun _ => l) l' (fun _ => hl) hl' u ζ
  rw [tx, ← e, ← trace_eq]
  refine (hr.carry (inl U) id _ (comp_inj u) _ (fun t => ?_) (fun x => rfl) (Finset.univ.filter fun τ' => τ'.comp (algebraMap K E) = u.comp (algebraMap K N))
    (reps_id _ _ fun _ => rfl) (fun t k => FunctorialLifts₂.ps k ((l t).map (LanglandsGroupStatements.ex · ζ))) fun x k _ => ?_).trans ?_
  · simpa using hu t
  · rw [cy_inl_eq_trace_pow, ← uni_pow, hU () x]; rfl
  · simp [FunctorialLifts₂.ps, tx]

theorem div_dvd {f j k : ℕ} (hf : 0 < f) : f ∣ j * k ↔ f / j.gcd f ∣ k := by
  have g := Nat.gcd_pos_of_pos_right j hf
  have c := Nat.coprime_div_gcd_div_gcd g
  rw [← c.symm.dvd_mul_left, ← Nat.mul_dvd_mul_iff_left (b := f / j.gcd f) g, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem cls [IsGalois K N] (wr : WreathRulesAndCycleRepresentatives) (hr : TensorTraceFormula r) (Q : Pl N) (a : Sys E) (j : ℕ) (H : CompactLGroup Gal(N/K) (fun _ : Unit => E →ₐ[K] N) fun _ => f.rank) (b : (E →ₐ[K] N) → Pl E)
    (cd : ∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → Nat.card {x : E →ₐ[K] N // b x = w} = w.asIdeal.inertiaDeg (𝓞 K))
    (cx : ∀ x : E →ₐ[K] N, (b x).under (𝓞 K) = Q.under (𝓞 K) ∧ ∀ (σ : Gal(N/K)) (j : ℕ), IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ →
        b (σ • x) = b x ∧ (σ • x = x ↔ (b x).asIdeal.inertiaDeg (𝓞 K) ∣ j)) (h1 : IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) H.right)
    (h2 : ∀ (x : E →ₐ[K] N) (k e : ℕ), H.right ^ k • x = x → placeAbsNorm₂ (Q.under (𝓞 K)) ^ (j * k) = placeAbsNorm₂ (b x) ^ e → cycleEntryTrace H () x k = FunctorialLifts₂.ps e (a (b x))) :
    (r H).val.trace = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = Q.under (𝓞 K)}, FunctorialLifts₂.ps (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (a w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K)) := by
  have fr := s_fr K N
  obtain ⟨⟨T, hT⟩, pr⟩ := wr.2 Gal(N/K) (E →ₐ[K] N) H.right
  obtain ⟨S, hS, -⟩ := s_GodementJacquet_St_fib K E (Q.under (𝓞 K))
  have per : ∀ y : E →ₐ[K] N, minimalPeriod (H.right • ·) y = (b y).asIdeal.inertiaDeg (𝓞 K) / j.gcd ((b y).asIdeal.inertiaDeg (𝓞 K)) := fun y => by
    refine Nat.dvd_right_iff_eq.1 fun k => ?_
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, ← div_dvd (placeNorm_eq_pow_inertiaDeg _).1]
    exact ((cx y).2 _ _ (by rw [pow_mul]; exact fr.pow Q _ _ k (pow_pos (zero_lt_placeNorm _) _) h1)).2
  rw [hr H T hT, show {w : Pl E | w.under (𝓞 K) = Q.under (𝓞 K)} = ↑S from Set.ext fun w => (hS w).symm, finprod_mem_coe_finset,
    ← Finset.prod_fiberwise_of_maps_to (t := S) (g := b) fun y _ => (hS _).2 (cx y).1]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨f0, nw⟩ := placeNorm_eq_pow_inertiaDeg (K := K) w
  rw [(hS w).1 hw] at nw
  have g1 := Nat.gcd_dvd_left j (w.asIdeal.inertiaDeg (𝓞 K))
  have g2 := Nat.gcd_dvd_right j (w.asIdeal.inertiaDeg (𝓞 K))
  rw [Finset.prod_congr rfl (g := fun _ => FunctorialLifts₂.ps (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (a w)) fun y hy => ?_, Finset.prod_const]
  · refine congrArg _ ?_
    have c := pr T hT ℕ (fun x => if b x = w then 2 else 1) fun x => by rw [((cx x).2 _ _ h1).1]
    simp only [ite_pow, one_pow, ← Finset.prod_filter] at c
    rw [Finset.prod_const, Finset.prod_congr rfl (g := fun _ => 2 ^ (w.asIdeal.inertiaDeg (𝓞 K) / j.gcd (w.asIdeal.inertiaDeg (𝓞 K)))) fun y hy => by
      rw [per, (Finset.mem_filter.1 hy).2], Finset.prod_const, ← pow_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, cd w ((hS w).1 hw)] at c
    have c := Nat.pow_right_injective le_rfl c
    refine Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd f0 g2) (Nat.gcd_pos_of_pos_right j f0)) ?_
    exact c.symm.trans (Nat.div_mul_cancel g2).symm
  · have e := (Finset.mem_filter.1 hy).2
    rw [h2 y _ (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl), e]
    rw [per, e, nw, ← pow_mul, ← Nat.mul_div_assoc _ g2, ← Nat.mul_div_assoc _ g1, mul_comm]

theorem sat [IsGalois K N] (wr : WreathRulesAndCycleRepresentatives) (hr : TensorTraceFormula r) (h1 : ∀ σ : Gal(N/K), (∀ x : E →ₐ[K] N, σ • x = x) → r (inr σ) = 1) (cyc : Cyc K N E) (cl : (dat K N h).Classes)
    (s : (dat K N h).SatLift r Y) (v : Pl K) (a : Sys E) (hv : ∀ w : Pl E, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ f.HasIsobaricSatakeParameters w (a w)) :
    ∃ b, Y.HasIsobaricSatakeParameters v b ∧ ∀ j : ℕ, FunctorialLifts₂.ps j b =
      ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v}, FunctorialLifts₂.ps (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (a w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K)) := by
  have fr := s_fr K N
  obtain ⟨Q, rfl⟩ := fr.onto v
  obtain ⟨cd, cx⟩ := cyc Q fun w hw => (hv w hw).1
  have gd : (dat K N h).Good Q fun _ x => a (below x.toRingHom Q) := fun _ x => (hv _ (cx x).1).2
  obtain ⟨σ, hσ⟩ := fr.ex Q
  obtain ⟨G, hG, -⟩ := cl.ex Q _ 1 σ gd (by rwa [pow_one])
  refine ⟨_, (s Q _ G gd hG _).2 ⟨rfl, fun τ hτ => h1 τ fun x => ((cx x).2 τ 0 (by rwa [pow_zero])).2.2 (dvd_zero _)⟩, fun j => ?_⟩
  have hH := cl.pow Q _ 1 G j hG
  rw [one_mul] at hH
  rw [FunctorialLifts₂.ps, uni_pow, ← map_pow]
  exact cls wr hr Q a j _ _ cd cx hH.1 (hH.2 ())

end GeneralLinearForms.Twisted.AsaiTensorInduction
