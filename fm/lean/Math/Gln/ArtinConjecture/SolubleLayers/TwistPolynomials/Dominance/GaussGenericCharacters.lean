import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.AdditiveCharacters
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa IsLocalRing
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S : Set (Place p)} {g h : 𝔾 p}
  {R R' : Subalgebra C.X.Λ C.O} {B T : Type} [CommRing B] [CommGroup T] {χ χ₀ : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {u u' : C.Oˣ}

theorem nonunit_map [IsLocalRing B] (s : C.Small R) (k : C.X.Λ →+* B) (f : B →+* R) (e : ∀ a, f (k a) = algebraMap _ _ a) {x} (h : ¬ IsUnit x) : ¬ IsUnit (f x) := by
  have := C.cnl s
  obtain ⟨a, ha⟩ := C.residue s (f x)
  have h1 : k a ∈ maximalIdeal B := (Submodule.sub_mem_iff_right (maximalIdeal B) h).1 fun u => ha (by simpa [e] using u.map f)
  exact (Submodule.sub_mem_iff_left (maximalIdeal R) fun u => h1 (((C.isLocalHom s).1 a u).map k)).1 ha

theorem p_nonunit (s : C.Small R) : ¬ IsUnit (p : R) := fun u => C.X.p_mem_maximalIdeal ((C.isLocalHom s).1 _ (by simpa using u))
theorem pComplete (s : C.Small R) : PComplete p R := have := C.cnl s; .of_mem (maximalIdeal R) (p_nonunit s)

variable (R) in
def One (u : C.Oˣ) : Prop := ∃ x : R, ¬ IsUnit (x - 1) ∧ (x : C.O) = u

theorem One.mono (h : One R u) (s : C.Small R) (s' : C.Small R') (le : R ≤ R') : One R' u := by
  have := C.cnl s
  obtain ⟨x, n, e⟩ := h
  exact ⟨Subalgebra.inclusion le x, nonunit_map s' (algebraMap _ R) (Subalgebra.inclusion le).toRingHom (fun _ => rfl) n, e⟩

theorem One.mul (h : One R u) (h' : One R u') (s : C.Small R) : One R (u * u') := by
  have := C.cnl s
  obtain ⟨x, n, e⟩ := h
  obtain ⟨y, m, f⟩ := h'
  refine ⟨x * y, ?_, by simp [e, f]⟩
  rw [show x * y - 1 = y * (x - 1) + (y - 1) by ring]
  exact (maximalIdeal R).add_mem (Ideal.mul_mem_left _ _ n) m

def HasSmallValues (ρ : T →* C.Oˣ) : Prop := ∃ R, C.Small R ∧ ∀ t, One R (ρ t)

theorem hasSmallValues_one : HasSmallValues (1 : T →* C.Oˣ) := (C.integral 0 isIntegral_zero).imp fun _ s => ⟨s.1, fun _ => ⟨1, by simp, rfl⟩⟩
theorem HasSmallValues.comp {T' : Type} [CommGroup T'] (h : HasSmallValues ρ) (l : T' →* T) : HasSmallValues (ρ.comp l) := h.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩
theorem HasSmallValues.mul : HasSmallValues ρ → HasSmallValues θ → HasSmallValues (ρ * θ) := fun ⟨_, s, h⟩ ⟨_, s', h'⟩ =>
  (C.directed s s').imp fun _ ⟨k, l, l'⟩ => ⟨k, fun t => ((h t).mono s k l).mul ((h' t).mono s' k l') k⟩
theorem HasSmallValues.mem (h : HasSmallValues ρ) : ∃ R, C.Small R ∧ ∀ t, (ρ t : C.O) ∈ R := h.imp fun _ s => ⟨s.1, fun t => (s.2 t).elim fun x e => e.2 ▸ x.2⟩

theorem HasSmallValues.lift (h : HasSmallValues ρ) (s : C.Small R) (m : ∀ t, (ρ t : C.O) ∈ R) : ∃ r : T →* Rˣ, (∀ t, ¬ IsUnit ((r t : R) - 1)) ∧ ∀ t, ((r t : R) : C.O) = ρ t := by
  refine ⟨(((Units.coeHom _).comp ρ).codRestrict R m).toHomUnits, fun t u => ?_, fun _ => rfl⟩
  obtain ⟨R', s', h⟩ := h
  obtain ⟨R'', k, l, l'⟩ := C.directed s s'
  obtain ⟨x, n, e⟩ := (h t).mono s' k l'
  obtain rfl : x = ⟨ρ t, l (m t)⟩ := Subtype.ext e
  exact n (u.map (Subalgebra.inclusion l))

variable (L) in
def Mul (γ : 𝔾 p → T) : Prop := ∀ g ∈ L, ∀ h ∈ L, γ (g * h) = γ g * γ h
variable (L) in
def Triv (γ : 𝔾 p → T) (H : Subgroup (𝔾 p)) : Prop := ∀ g ∈ H, g ∈ L → γ g = 1
def Mul.hom (k : Mul L γ) : L.toSubgroup →* T := .mk' (fun g => γ g) fun g h => k g g.2 h h.2
theorem Mul.pow (k : Mul L γ) (hg : g ∈ L) (n : ℕ) : γ (g ^ n) = γ g ^ n := map_pow k.hom ⟨g, hg⟩ n
theorem Mul.inv (k : Mul L γ) (hg : g ∈ L) : γ g⁻¹ = (γ g)⁻¹ := map_inv k.hom ⟨g, hg⟩
theorem Mul.conj (k : Mul L γ) (hg : g ∈ L) (hh : h ∈ L) : γ (g * h * g⁻¹) = γ h := by
  rw [k _ (mul_mem hg hh) _ (inv_mem hg), k g hg h hh, k.inv hg]; simp
theorem Mul.stable (k : Mul L γ) : IsStable L {v : Place p | ¬ Triv L γ v.I} := fun g (hg : g ∈ L) _ n t => n fun _ i l =>
  (k.conj hg l).symm.trans (t _ (Place.conj_mem_I_smul.2 i) (mul_mem (mul_mem hg l) (inv_mem hg)))

theorem exists_pow_mem (M : LimitField p) (g : 𝔾 p) : ∃ n, n ≠ 0 ∧ g ^ n ∈ M :=
  (Subgroup.exists_pow_mem_of_index_ne_zero (H := M.toSubgroup) Subgroup.index_ne_zero_of_finite g).imp fun _ h => ⟨h.1.ne', h.2.2⟩

variable [TopologicalSpace T] [IsFiniteZpModule p T]

variable (L) in
structure Hom (γ : 𝔾 p → T) : Prop where
  mul : Mul L γ
  cont : ContinuousOn γ L
  bdd : Bdd {v : Place p | ¬ Triv L γ v.I}

theorem Hom.mono (k : Hom L γ) (le : L' ≤ L) : Hom L' γ :=
  ⟨fun g hg h hh => k.1 g (le hg) h (le hh), k.2.mono le, bdd_subset k.3 fun _ n t => n fun g i l => t g i (le l)⟩

theorem Hom.lift (k : Hom L γ) (u : ∀ v ∉ S, Triv L γ v.I) : ∃ f : Cl L.toSubgroup S →ₜ* T, ∀ g ∈ L, f (cl L S g) = γ g := by
  obtain ⟨f, hf⟩ := Cl.exists_lift (K := L.toSubgroup) (S := S) (A := T) (fun a n => (not_forall.1 (mt IsFiniteZpModule.eq_one n)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩)
    ⟨k.mul.hom, k.cont.restrict⟩ fun v hv g i => u v hv g i g.2
  exact ⟨f, fun g hg => by rw [cl_of_mem hg, hf]; rfl⟩

theorem IsAdd.toHom {W a} (k : IsAdd L S W a) (b : Bdd S) : Hom L fun g => Multiplicative.ofAdd (a g) :=
  ⟨k.1, continuousOn_iff_continuous_restrict.2 k.2, bdd_subset b fun v => Not.imp_symm (k.3 v)⟩

theorem hom_cl (b : Bdd S) (f : Cl L.toSubgroup S →ₜ* T) : Hom L fun g => f (cl L S g) :=
  ⟨fun g hg h hh => by simp only [cl_mul hg hh, map_mul], continuousOn_iff_continuous_restrict.2 ((f.comp (toCl L.toSubgroup S)).continuous.congr fun g => congrArg f (cl_coe g).symm),
    bdd_subset b fun v => Not.imp_symm fun n g i _ => by simp [cl_eq_one_of_mem_I n i]⟩

variable (R ρ) in
structure IsSmallEvaluation (k : Iwasawa R T →+* C.O) : Prop where
  alg : ∀ r, k (algebraMap R _ r) = r
  eq : ∀ t, k (of R t) = ρ t
  small : ∃ R', C.Small R' ∧ ∀ x, k x ∈ R'

theorem HasSmallValues.ev (h : HasSmallValues ρ) (s : C.Small R) : ∃ k, IsSmallEvaluation R ρ k := by
  obtain ⟨R', s', m⟩ := h.mem
  obtain ⟨R'', k, l, l'⟩ := C.directed s s'
  obtain ⟨r, n, e⟩ := h.lift k fun t => l' (m t)
  have := C.cnl k
  exact ⟨R''.val.toRingHom.comp (eval (Subalgebra.inclusion l).toRingHom (maximalIdeal R'') r (.of_sub_one_mem (p_nonunit k) n)),
    by simp, by simp [e], R'', k, fun _ => Subtype.prop _⟩

theorem hasSmallValues_of [IsLocalRing B] [PComplete p B] (a : C.X.Λ →+* B) (k : Iwasawa B T →+* C.O) (alg : ∀ x, k (algebraMap B _ (a x)) = algebraMap _ _ x)
    (s : ∃ R, C.Small R ∧ ∀ x, k x ∈ R) (e : ∀ t, k (of B t) = ρ t) : HasSmallValues ρ := s.imp fun R ⟨s, m⟩ => ⟨s, fun t => ⟨k.codRestrict R m (of B t), by
  rw [← map_one (k.codRestrict R m), ← map_sub]
  exact nonunit_map s ((algebraMap B _).comp a) _ (fun x => Subtype.ext (alg x)) fun u => by simpa using u.map (aug B T), e t⟩⟩

theorem point_char {b f} (h : C.IsPoint L b S χ f) : ∃ ρ : Cl L.toSubgroup S →* C.Oˣ, HasSmallValues ρ ∧ ∀ g ∈ L, ρ (cl L S g) = χ g * cond b (C.om g) 1 :=
  have := System.zpFinite h.level
  ⟨(Units.map f.toMonoidHom).comp (univChar _ _), hasSmallValues_of (.id _) f.toRingHom f.commutes h.small fun _ => rfl,
    fun g hg => Units.ext ((h.eq g hg).trans (by cases b <;> simp))⟩

theorem char_mem (h : C.IsChar L χ) : ∃ R, C.Small R ∧ ∀ g ∈ L, (χ g : C.O) ∈ R := by
  obtain ⟨S, f, h⟩ := h
  exact h.small.imp fun R s => ⟨s.1, fun g hg => by have := s.2 (of _ (cl L S g)); rwa [h.eq g hg] at this⟩

theorem HasSmallValues.isClosed (h : HasSmallValues ρ) : IsClosed (ρ.ker : Set T) := by
  obtain ⟨R, s, m⟩ := h.mem
  obtain ⟨r, n, e⟩ := h.lift s m
  have := C.cnl s
  refine isClosed_of_closure_subset fun x hx => Units.ext ((e x).symm.trans (congrArg Subtype.val (?_ : (r x : R) = 1)))
  refine eq_of_forall_mk_eq (maximalIdeal R) fun k => Ideal.Quotient.eq.2 ?_
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (J := maximalIdeal R) (p_nonunit s) n k
  obtain ⟨y, a, b⟩ := mem_closure_iff.1 hx {y | x / y ∈ U} (U.isOpen.preimage (by fun_prop)) (by simp)
  have : r y = 1 := Units.ext (Subtype.ext ((e y).trans (congrArg Units.val b)))
  simpa [this] using hU _ a

theorem HasSmallValues.isChar (h : HasSmallValues ρ) (k : Hom L γ) :
    C.IsChar L (fun g => ρ (γ g)) ∧ ∃ S, IsLevel L S ∧ ∀ g ∈ L, IsOfFinOrder (cl L S g) → IsOfFinOrder (γ g) := by
  obtain ⟨S, hS, sub⟩ := bdd_level (bdd_union k.bdd D.R_primeSet.finite)
  obtain ⟨l, hl⟩ := k.lift (S := S) fun v => Not.imp_symm fun n => sub (.inl n)
  obtain ⟨R, s, -⟩ := h.mem
  obtain ⟨f, e⟩ := h.ev s
  refine ⟨⟨S, AlgHom.comp ⟨f.comp (mapCoeff T (algebraMap C.X.Λ R)), fun a => ?_⟩ (push _ l), hS _, fun _ r => sub (.inr r), by simp,
    e.small.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩, fun g hg => ?_⟩, S, hS _, fun g hg o => hl g hg ▸ l.toMonoidHom.isOfFinOrder o⟩
  · simp [e.alg]
  · simp [e.eq, hl g hg]

theorem HasSmallValues.isTwist [IsMulTorsionFree T] (h : HasSmallValues ρ) (k : Hom L γ) (u : ∀ v, Inert D L v → Triv L γ v.I) : C.IsTwist L fun g => ρ (γ g) :=
  ⟨(h.isChar k).1, (h.isChar k).2.imp fun _ s => ⟨s.1, fun g hg o => by rw [(s.2 g hg o).eq_one', map_one]⟩, fun v hv g i l => by simp [u v hv g i l]⟩

theorem exists_lift {b f} (h : C.IsPoint L b S χ f) (k : Hom L γ) (u : ∀ v ∉ S, Triv L γ v.I) (hρ : HasSmallValues ρ) (e : ∀ g ∈ L, χ g = χ₀ g * ρ (γ g))
    (s : C.Small R) (m : ∀ g ∈ L, (χ₀ g : C.O) ∈ R) : ∃ Φ : Iwasawa C.X.Λ (Cl L.toSubgroup S) →+* Iwasawa R T,
    (∀ a, Φ (algebraMap _ _ a) = algebraMap R _ (algebraMap C.X.Λ R a)) ∧ (∀ g ∈ L, ∃ r, Φ (of _ (cl L S g)) = algebraMap R _ r * of R (γ g)) ∧
    ∀ {θ j ψ}, IsSmallEvaluation R θ j → (∀ g ∈ L, ψ g = χ₀ g * θ (γ g)) → ∃ f', C.IsPoint L b S ψ f' ∧ ∀ x, f' x = j (Φ x) := by
  have := System.zpFinite h.level
  have := C.cnl s
  obtain ⟨l, hl⟩ := k.lift u
  obtain ⟨c, sc, hc⟩ := point_char h
  have val : ∀ g ∈ L, (c * ρ.comp l.toMonoidHom⁻¹) (cl L S g) = χ₀ g * cond b (C.om g) 1 := fun g hg => by
    change c _ * ρ (l _)⁻¹ = _
    rw [hc g hg, hl g hg, e g hg, map_inv, mul_right_comm, mul_inv_cancel_right]
  obtain ⟨r, n, hr⟩ := (sc.mul (hρ.comp l.toMonoidHom⁻¹)).lift s fun x => by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [← cl_coe, val g g.2]
    exact mul_mem (m g g.2) (by cases b; exacts [one_mem R, intCast_mem R _])
  obtain ⟨tw, htw⟩ := Iwasawa.exists_twist (maximalIdeal R) (p_nonunit s) r (.of_sub_one_mem (p_nonunit s) n)
  obtain ⟨Φ, h1, h2⟩ : ∃ Φ : Iwasawa C.X.Λ (Cl L.toSubgroup S) →+* Iwasawa R T, (∀ a, Φ (algebraMap _ _ a) = algebraMap R _ (algebraMap C.X.Λ R a)) ∧
      ∀ g ∈ L, Φ (of _ (cl L S g)) = algebraMap R _ (r (cl L S g)) * of R (γ g) :=
    ⟨((push R l).comp tw.toAlgHom).toRingHom.comp (mapCoeff _ (algebraMap _ R)), by simp, fun g hg => by simp [htw, hl g hg]⟩
  refine ⟨Φ, h1, fun g hg => ⟨_, h2 g hg⟩, fun {θ j ψ} ev eq => ⟨⟨j.comp Φ, by simp [h1, ev.alg]⟩,
    ⟨h.level, h.R_subset, h.branch, ev.small.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩, fun g hg => ?_⟩, fun _ => rfl⟩⟩
  change j (Φ _) = _
  rw [h2 g hg, map_mul, ev.alg, ev.eq, hr, val g hg]
  cases b <;> simp [eq g hg, mul_right_comm]

section
variable {j : Iwasawa R T →+* C.O} (G : C.Gauss R (fun t => θ t) j)
include G
theorem gauss_ev : IsSmallEvaluation R θ j := ⟨G.alg, G.eq, G.small⟩

theorem gauss_kill (i : C.O →+* B) (F : Iwasawa R T →+* B) (e : ∀ r, F (algebraMap R _ r) = i r) {x} (h : i (j x) = 0) : F x = 0 := by
  have := C.cnl G.base
  have := G.gauss (RingHom.ker i) x h
  rw [← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _)] at this
  exact (Ideal.map_le_iff_le_comap (K := RingHom.ker F)).2 (fun r hr => (e r).trans ((Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker i)).1 hr)) this

theorem gauss_isUnit {k} (e : IsSmallEvaluation R ρ k) {x} (h : IsUnit (k x)) : IsUnit (j x) := by
  rw [C.isUnit_iff] at h ⊢
  exact mt (gauss_kill G C.red (C.red.comp k) (by simp [e.alg])) h
end

theorem generic_small (G : C.GenericOver R fun t => θ t) : HasSmallValues θ := by
  obtain ⟨R, j, -, -, G⟩ := G ∅ (by simp)
  have := C.cnl G.base
  have := pComplete G.base
  exact hasSmallValues_of (algebraMap _ R) j (fun _ => G.alg _) G.small G.eq

theorem gauss_eq_one {j} (G : C.Gauss R (fun t => θ t) j) {r} (hr : r ∈ R) {t} (h : C.red (r * θ t) = 1) : t = 1 := by
  classical
  have := gauss_kill G ((algebraMap _ _).comp C.red) (mapCoeff T (C.red.comp R.val.toRingHom)) (by simp)
    (x := algebraMap R _ ⟨r, hr⟩ * of R t - 1) (by rw [map_sub, map_mul, G.alg, G.eq, RingHom.comp_apply, map_sub, h]; simp)
  rw [map_sub, sub_eq_zero, map_mul, mapCoeff_of, mapCoeff_algebraMap, map_one] at this
  refine IsFiniteZpModule.eq_one fun U => by_contra fun n => ?_
  have := congrArg (fun x => (proj U x).coeff 1) this
  simp [MonoidAlgebra.one_def, Finsupp.single_apply, n] at this

variable (T) in
theorem exists_genericOver [IsMulTorsionFree T] (s : C.Small R) : ∃ θ : T →* C.Oˣ, C.GenericOver R fun t => θ t := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis T
  obtain ⟨t, ht⟩ := C.gauss_stable s (Fin n)
  have key : ∀ s : Finset C.O, (∀ z ∈ s, IsIntegral C.X.Λ z) → ∃ θ : T →* C.Oˣ, HasSmallValues θ ∧ (∀ i, (θ (e.symm (.ofAdd (Pi.single i 1))) : C.O) = 1 + t i) ∧
      ∃ R₁ j, R ≤ R₁ ∧ (∀ z ∈ s, z ∈ R₁) ∧ C.Gauss R₁ (fun t => θ t) j := by
    intro s hs
    obtain ⟨R₁, sm, le, m, j, jX, jC, js, jd⟩ := ht s hs
    have := C.cnl sm
    have := pComplete sm
    let k : Iwasawa R₁ T →+* C.O := j.comp (coords R₁ e).toAlgHom.toRingHom
    have alg : ∀ r, k (algebraMap R₁ _ r) = r := fun r => (congrArg j ((coords R₁ e).commutes r)).trans (jC r)
    have ks : ∃ R', C.Small R' ∧ ∀ x, k x ∈ R' := js.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩
    refine ⟨(Units.map k.toMonoidHom).comp (univChar _ _), hasSmallValues_of (algebraMap _ R₁) k (fun _ => alg _) ks fun _ => rfl,
      fun i => (congrArg j (coords_of_basis e i)).trans (by simp [jX]), R₁, k, le, m, sm, alg, fun _ => rfl, ks, fun I x hx => ?_⟩
    have dv := (jd (k x) (coords R₁ e x)).1 dvd_rfl
    by_cases z : k x = 0
    · have : coords R₁ e x = 0 := MvPowerSeries.ext fun n => by simpa [z] using dv n
      rw [(map_eq_zero_iff _ (coords R₁ e).injective).1 this, map_zero]
    have : PComplete p (C.O ⧸ I) := .of_isNilpotent ((C.dvd_pow _ z).imp fun n d => by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (I.mem_of_dvd d hx))
    rw [← map_eq_zero_iff _ (coords (C.O ⧸ I) e).injective, coords_mapCoeff]
    exact MvPowerSeries.ext fun n => Ideal.Quotient.eq_zero_iff_mem.2 (I.mem_of_dvd (dv n) hx)
  obtain ⟨θ, sθ, vθ, -⟩ := key ∅ (by simp)
  refine ⟨θ, fun s hs => ?_⟩
  obtain ⟨ρ, sρ, vρ, h⟩ := key s hs
  rwa [show θ = ρ from MonoidHom.ext fun x => by
    simpa [mul_inv_eq_one] using IsFiniteZpModule.apply_mem (e.symm : _ →ₜ* T) _ (sθ.mul (sρ.comp invMonoidHom)).isClosed
      (fun i => by simpa [mul_inv_eq_one] using Units.ext ((vθ i).trans (vρ i).symm)) (e x)]

end ArtinSoluble.G.CharacterDominance
