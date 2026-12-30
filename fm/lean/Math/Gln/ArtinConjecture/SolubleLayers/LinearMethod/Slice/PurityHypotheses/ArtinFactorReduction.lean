import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PurityHypotheses.SimpleFactors
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
open Function Charts Filter
open G (Spec deg Distinct)
open G.PlaceDescent (mem_prime_symm mem_prime_trans mem_prime_of_le smul_mem_prime)
open G.Can (BundledLayer)
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O ι κ σ : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe} {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {π : κ → ι} {B L N : BundledLayer D.toR} {y : Gen X}

lemma exists_quot (le : L.U ≤ B.U) : ∃ (Δ : Type) (_ : Group Δ) (q : B.U.toSubgroup →* Δ), Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ L.U) ∧
    Nat.card Δ = L.U.toSubgroup.relIndex B.U :=
  have : (L.U.toSubgroup.subgroupOf B.U).Normal := ⟨fun x h g => (galois le).2 g g.2 x h⟩
  ⟨_, _, _, QuotientGroup.mk'_surjective (L.U.toSubgroup.subgroupOf B.U), QuotientGroup.eq_one_iff, rfl⟩

lemma count {Δ Ω : Type} [Group Δ] [Fintype Δ] [Field Ω] [CharZero Ω] [DecidableEq Ω] {χ : σ → Δ →* Ω} (inj : Injective χ) (c : Fintype.card σ = Fintype.card Δ) (φ : Δ) :
    Finset.card {s | χ s φ = 1} * orderOf φ = Fintype.card Δ := by
  classical
  have o (g) : ∑ s, χ s g = if g = 1 then (Fintype.card Δ : Ω) else 0 := by
    have top := ((linearIndependent_monoidHom Δ Ω).comp _ inj).span_eq_top_of_card_eq_finrank' (by simpa)
    have e := LinearMap.ext_on_range (f := Fintype.linearCombination Ω fun g => ∑ s, χ s g⁻¹) (g := (Fintype.card Δ : Ω) • .proj 1) top fun t => by
      have z (s) (n : s ≠ t) := sum_hom_units_eq_zero (χ t * invMonoidHom.comp (χ s)) fun e => n (inj (MonoidHom.ext fun g =>
        (eq_of_mul_inv_eq_one (DFunLike.congr_fun e g)).symm))
      simp only [Fintype.linearCombination_apply, Finset.smul_sum]
      rw [Finset.sum_comm, Fintype.sum_eq_single t (by simpa using z)]; simp [fun g => ((Group.isUnit g).map (χ t)).ne_zero]
    simpa [Pi.single_apply] using DFunLike.congr_fun e (Pi.single g⁻¹ 1)
  have e := Finset.sum_comm (s := .univ) (t := .univ) (f := fun s g => (χ s).comp (Subgroup.zpowers φ).subtype g)
  have i (s) : (χ s).comp (Subgroup.zpowers φ).subtype = 1 ↔ χ s φ = 1 := DFunLike.ext_iff.trans (Subtype.forall.trans (Subgroup.zpowers_le (H := (χ s).ker)))
  simp only [sum_hom_units, i, Fintype.card_zpowers] at e
  simp [o, ← Finset.sum_filter] at e; exact_mod_cast e

lemma count_dual [DecidableEq y.Ω] {θ : σ → 𝔾 p → y.V.O} (d : Dual B.U L.U θ) {φ f} (m : φ ∈ B.U) (o : ∀ n, φ ^ n ∈ L.U ↔ f ∣ n) :
    Finset.card {s | θ s φ = 1} * f = L.U.toSubgroup.relIndex B.U := by
  obtain ⟨Δ, _, q, sur, ker, c⟩ := exists_quot d.le
  have := Nat.finite_of_card_ne_zero (α := Δ) (by obtain ⟨k, e⟩ := d.degree; rw [c, ← d.card, e]; exact NeZero.ne _)
  have := Fintype.ofFinite Δ
  have ex (s) : ∃ χ : Δ →* y.Ω, ∀ g, χ (q g) = θ s g := by
    let χ : B.U.toSubgroup →* y.Ω := ⟨⟨fun g => θ s g, congrArg Subtype.val (d.triv s 1 (one_mem _))⟩, fun a b => congrArg Subtype.val (d.mul s a a.2 b b.2)⟩
    exact ⟨(Units.coeHom _).comp (q.liftOfSurjective sur ⟨χ.toHomUnits, fun g h => Units.ext (congrArg Subtype.val (d.triv s g ((ker g).1 h)))⟩),
      fun g => congrArg Units.val (q.liftOfRightInverse_comp_apply ..)⟩
  choose χ h using ex
  rw [Nat.card_eq_fintype_card] at c
  rw [← c, ← count (χ := χ) (fun s t e => d.inj s t fun g m => Subtype.ext (by rw [← h s ⟨g, m⟩, e, h])) (d.card.trans c.symm) (q ⟨φ, m⟩)]
  congr 1; simp [h]
  exact Nat.dvd_right_iff_eq.1 fun n => by rw [← o, orderOf_dvd_iff_pow_eq_one, ← map_pow, ker]; rfl

variable (M y L W) in
def bar (t : Bool) (S : Finset ι) : Polynomial y.V.κ := G.ev (Polynomial.C.comp y.V.red ∘ M.A t false (.of L) y.x 1 W) fun i => if i ∈ S then .X else 0

namespace Ok
lemma pow_mem (k : Ok M Q N y) {z : PlaceAboveAuxiliaryPrime D} (s : z.1.w.Split D.K L.U) (n) : (z.mark L.U).φ ^ n ∈ N.U ↔ deg D.K N.U z.1.w ∣ n := by
  refine .trans ?_ (z.1.isDeep.isFrob.pow_mem_iff N.le_K (k.unram _ (by simpa [PlaceAboveAuxiliaryPrime.w] using PlaceAboveAuxiliaryPrime.notMem (z.1, 1) y.x.T)) n)
  have c := (galois (B := .K _) N.le_K).2
  change ((z.2 : 𝔾 p) * z.1.φ ^ deg D.K L.U z.w * (z.2 : 𝔾 p)⁻¹) ^ n ∈ _ ↔ _
  rw [deg_placeAboveAuxiliaryPrime, G.PlaceDescent.deg_eq_one.2 s, pow_one, conj_pow]
  exact ⟨fun h => by simpa [mul_assoc] using c _ z.2⁻¹.2 _ h, c _ z.2.2 _⟩

set_option maxHeartbeats 600000 in
lemma abel (k : Ok M Q N y) {θ : σ → 𝔾 p → y.V.O} (d : Dual L.U N.U θ) (o : Above L.U N.U W W' π) (m : ∀ i, (W i).1 ∈ Q) (t) (S : Finset ι) {φ f}
    (hφ : φ ∈ L.U) (ord : ∀ n, φ ^ n ∈ N.U ↔ f ∣ n) (h : ∀ i ∈ S, ((W i).mark L.U).φ * φ⁻¹ ∈ N.U ∧ deg L.U N.U (W i).w = f) :
    ∃ (F : Polynomial y.V.O) (n : ℕ), n * f = N.U.toSubgroup.relIndex L.U ∧ F.map y.V.red = bar M W L y t S ^ n ∧
      ∀ {O : Type} [CommRing O] (j : y.V.O →+* O) u, G.ev (j ∘ M.A t false (.of N) y.x 1 W') (fun a => if π a ∈ S then u else 0) = F.eval₂ j (f * u) := by
  classical
  have a := (k.mono d.le).atN o.lower m
  refine ⟨∏ s, line (M.A t false (.of L) y.x (θ s) W) fun i => if i ∈ S then 1 else 0, _, count_dual d hφ ord, ?_, fun j u => ?_⟩
  · rw [Polynomial.map_prod, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun s _ => ?_
    have a : At false (.of L) y.x (θ s) W := { a with fin := d.isFin (L := .of L) (L' := .of N) k.unram s }
    have v (i) (m : i ∈ S) : θ s ((W i).mark L.U).φ = θ s φ := by simpa [d.triv s _ (h i m).1] using d.mul s _ (d.le (h i m).1) φ hφ
    simp only [Polynomial.map, eval₂_line, mul_ite, apply_ite (Polynomial.C.comp y.V.red), map_one, map_zero, mul_one, mul_zero, bar, ev_ite]
    split_ifs with e
    · exact Finset.sum_congr rfl fun J m => congrArg (Polynomial.C · * _) (k.laws.red_A k.reg t a J fun i h => (v i (Finset.mem_powerset.1 m h)).trans e)
    rw [Finset.sum_eq_single_of_mem ∅ (by simp) fun J m n => ?_, k.one a]; simp
    obtain ⟨i, h⟩ := Finset.nonempty_iff_ne_empty.2 n
    rw [Meas.A, if_neg fun z => e ((v i (Finset.mem_powerset.1 m h)).symm.trans (z i h)), map_zero, zero_mul]
  refine (k.laws.ev_artin k.reg t (L := .of L) (L' := .of N) d a k.unram o j fun i => if i ∈ S then u else 0).trans ?_
  simp only [Polynomial.eval₂_finset_prod, eval₂_line, one_mul]
  exact Finset.prod_congr rfl fun s _ => congrArg (G.ev _) (funext fun i => by split_ifs with m; simp [(h i m).2]; simp)

lemma linear (k : Ok M Q N y) (d : Distinct N.U fun i => (W i).w) (m : ∀ i, (W i).1 ∈ Q) (t i) :
    M.A t false (.of N) y.x 1 W {i} = M.A t false (.of N) y.x 1 (fun _ : Unit => ((W i).1, 1)) {()} := by
  have a := k.atN (W := W ∘ fun _ : Unit => i) (fun _ _ _ => rfl) fun _ => m i
  have e := (k.laws.A_conj y.near t (k.laws.isUnit k.reg t a) a (W i).2⁻¹).trans (k.laws.A_comp y.near (k.atN d m) t fun _ _ _ => rfl)
  simpa [G.part] using (congrFun e {()}).symm

lemma linearω (k : Ok M Q (layerOmega D) y) (t) (q : Q) :
    y.V.red (M.A t false (.of (layerOmega D)) y.x 1 (fun _ : Unit => (q.1, 1)) {()}) = y.V.red (∑ b, M.BaseFieldPolynomials b y.x Q t {q}) / 2 := by
  obtain ⟨n, V, α, v⟩ := exists_above (L := .K) (L' := .of (layerOmega D)) (layerOmega D).le_K (k.atK false).distinct
  have m (a) : (V a).1 ∈ Q := v.fst a ▸ (α a).2
  have c : _ * deg D.K (layerOmega D).U (lnK Q q).w = _ := (v.card_fibre (galois (B := .K _) (layerOmega D).le_K) q).trans (G.Fld.relIndex_Kω D.toR)
  rw [deg_placeAboveAuxiliaryPrime, show deg D.K (layerOmega D).U (lnK Q q).1.w = 1 from G.PlaceDescent.deg_eq_one.2 (k.top.2 _ q.2), mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype] at c
  obtain ⟨a, b, ne, e⟩ := Finset.card_eq_two.1 c
  have i (x) : α x ∈ ({q} : Finset Q) ↔ x ∈ ({a, b} : Finset _) := by rw [← e]; simp
  have e (u) : quad (y.V.red ∘ M.A t false (.of (layerOmega D)) y.x 1 V) a b u = _ :=
    (ev_pair (by rw [comp_apply, k.one (k.atN v.upper m), map_one]) ne u).symm.trans <| .trans (congrArg _ (by simp only [comp_def, i]))
      (k.laws.ev_artinω k.reg t (k.atK false) v y.V.red fun i => if i ∈ ({q} : Finset Q) then u else 0)
  simp only [ev_ite, show ({q} : Finset Q).powerset = {∅, {q}} by ext; simp, quad, comp_apply, k.linear v.upper m,
    show ∀ a, (V a).1 = (α a).1 from v.fst, show α a = q by simpa using i a, show α b = q by simpa using i b] at e
  simp [k.one (k.atK _)] at e
  rw [eq_div_iff y.two_ne, Fintype.sum_bool, map_add]; apply mul_left_cancel₀ y.two_ne; linear_combination e 1 - e (-1)

lemma split (k : Ok M Q L y) (le : L.U ≤ D.Kω) (s : L.Splits Q) (m : ∀ i, (W i).1 ∈ Q) (t w) {n} {V : Fin n → PlaceAboveAuxiliaryPrime D} {π} (o : Above D.Kω L.U W V π) :
    bar M V L y t {a | π a = w} = (.C (y.V.red (∑ b, M.BaseFieldPolynomials b y.x Q t {⟨_, m w⟩}) / 2) * .X + .C 1) ^ L.U.toSubgroup.relIndex D.Kω := by
  have kω := k.mono (L := layerOmega D) le
  rw [← kω.linearω]
  generalize e : (_ + _ : Polynomial y.V.κ) = P
  refine G.IsLayer.induction (P := fun U => ∀ (h : G.IsLayer D.toR U) n (V : Fin n → PlaceAboveAuxiliaryPrime D) π, Above D.Kω U W V π →
    bar M V ⟨U, h⟩ y t {a | π a = w} = P ^ U.toSubgroup.relIndex D.Kω) (layerOmega D).is L.is le ?_ ?_ L.is n V π o
  · intro h n V π o
    have inj : Injective π := fun a b e => o.upper _ _ (mem_prime_trans (o.mem b) (e ▸ mem_prime_symm (o.mem a)))
    obtain ⟨a, rfl⟩ := surj o le_rfl w
    have m (a) : (V a).1 ∈ Q := o.fst a ▸ m _
    rw [bar, ev_ite, show Finset.powerset {b | π b = π a} = {∅, {a}} by ext; simp [inj.eq_iff, Finset.filter_eq'], ← e]
    simp [kω.one (kω.atN o.upper m), kω.linear o.upper m, o.fst, add_comm]
  intro B N hB _ le' le st ih hN n V π o
  have l := st.galois.le
  obtain ⟨n, U, α, β, u, v, rfl⟩ := factor (B := layerOmega D) (L := ⟨B, hB⟩) (N := ⟨N, hN⟩) o le l
  have ix := st.degree.resolve_left fun h => by simpa [G.Fld.relIndex_Kω] using Subgroup.relIndex_eq_one (H := D.Kω.toSubgroup) (K := D.K).2 (h.1.ge.trans le)
  obtain ⟨θ, d, -⟩ := exists_dual y (L := B) (L' := N) (k := 1) l (fun a x b y => by
    obtain ⟨Δ, _, q, -, ker, c⟩ := exists_quot (B := ⟨B, hB⟩) (L := ⟨N, hN⟩) l
    have := isCyclic_of_prime_card (c.trans ix)
    exact (ker (⟨a, x⟩ * ⟨b, y⟩ * ⟨a, x⟩⁻¹ * ⟨b, y⟩⁻¹)).1 (by simp only [map_mul, map_inv]; rw [mul_comm' (q _)]; simp)) (by simpa)
  have k := k.mono (L := ⟨N, hN⟩) le'
  have m (a) : (U a).1 ∈ Q := u.fst a ▸ m _
  obtain ⟨F, c, hc, r, val⟩ := k.abel (L := ⟨B, hB⟩) d v m t {a | α a = w} (φ := 1) (f := 1) (one_mem _) (by simp) fun i _ => by
    have s : (U i).1.w.Split D.K N := (s.2 _ (m i)).trans le'
    have s' : (U i).1.w.Split D.K B := s.trans l
    exact ⟨by simpa using (k.pow_mem (L := ⟨B, hB⟩) s' 1).2 (G.PlaceDescent.deg_eq_one.2 s).dvd,
      by simpa [G.PlaceDescent.deg_eq_one.2 s, G.PlaceDescent.deg_eq_one.2 s'] using (deg_mul (B := ⟨B, hB⟩) (L := ⟨N, hN⟩) l (U i)).symm⟩
  rw [← Subgroup.relIndex_mul_relIndex _ B.toSubgroup _ l le, pow_mul', ← ih hB _ _ _ u, ← hc, mul_one, ← r]
  simpa [bar, Polynomial.map] using val (Polynomial.C.comp y.V.red) .X

theorem central (k : Ok M Q N y) (le' : N.U ≤ L.U) (le : L.U ≤ D.Kω) (s : L.Splits Q) (comm : ∀ g ∈ L.U, ∀ h ∈ D.Kω, g * h * g⁻¹ * h⁻¹ ∈ N.U)
    (m : ∀ i, (W i).1 ∈ Q) (o : Above D.Kω N.U W W' π) (w t) : ∃ F : Polynomial y.V.O,
      (∀ u, G.ev (fun J => M.A t false (.of N) (y.x.map y.V.inc) 1 W' J / ∏ i ∈ J, (deg D.K N.U (W' i).w : y.Ω))
        (fun i => if i ∈ ({a | π a = w} : Finset κ) then u else 0) = F.eval₂ y.V.inc u) ∧
      F.map y.V.red = (.C (y.V.red (∑ b, M.BaseFieldPolynomials b y.x Q t {⟨_, m w⟩}) / 2) * .X + .C 1) ^ Finset.card {a | π a = w} := by
  obtain ⟨n, U, α, β, u, v, rfl⟩ := factor (B := layerOmega D) o le le'
  obtain ⟨e, he⟩ := G.IsLayer.induction (P := fun U => ∃ e, U.toSubgroup.relIndex L.U = p ^ e) L.is N.is le' ⟨0, by simp⟩ fun B C _ _ _ l st ⟨e, h⟩ => ⟨e + 1, by
    rw [← Subgroup.relIndex_mul_relIndex _ B.toSubgroup _ st.galois.le l, h, pow_succ', st.degree.resolve_left fun h => by
      simpa [G.Fld.relIndex_Kω] using Subgroup.relIndex_eq_one (H := D.Kω.toSubgroup) (K := D.K).2 (h.1.ge.trans (l.trans le))]⟩
  obtain ⟨θ, d, -⟩ := exists_dual y le' (fun a x b y => comm a x b (le y)) he
  have sw := s.2 _ (m w)
  have hφ : ((W w).mark L.U).φ ∈ L.U := by simpa using ((k.mono le').pow_mem sw 1).2 (G.PlaceDescent.deg_eq_one.2 sw).dvd
  have ω : deg D.K (layerOmega D).U (W w).1.w = 1 := G.PlaceDescent.deg_eq_one.2 (sw.trans le)
  obtain ⟨F, c, hc, r, val⟩ := k.abel d v (fun a => u.fst a ▸ m _) t {a | α a = w} hφ (k.pow_mem sw) fun i h => by
    obtain rfl : α i = w := by simpa using h
    refine ⟨?_, by simpa [u.fst, G.PlaceDescent.deg_eq_one.2 sw] using (deg_mul le' (U i)).symm⟩
    obtain ⟨g, hg, e⟩ := u.mem i
    have x : g⁻¹ * ((U i).2 * (W (α i)).2⁻¹).1 ∈ D.Kω.toSubgroup := G.PlaceDescent.deg_eq_one.1 ((deg_placeAboveAuxiliaryPrime _ _).trans ω)
      ⟨Place.mem_D.2 (by rw [mul_smul, inv_smul_eq_iff, e]; simp [PlaceAboveAuxiliaryPrime.w, u.fst, mul_smul]), D.K.toSubgroup.mul_mem (inv_mem ((layerOmega D).le_K hg)) (Subtype.property _)⟩
    have f (z : PlaceAboveAuxiliaryPrime D) : (z.mark L.U).φ = (z.2 : 𝔾 p) * z.1.φ ^ deg D.K L.U z.w * (z.2 : 𝔾 p)⁻¹ := rfl
    simpa [f, deg_placeAboveAuxiliaryPrime, u.fst, mul_assoc] using inv_mem (comm _ hφ _ ((mul_mem_cancel_left (inv_mem hg)).1 x))
  have f0 := G.CharacterDominance.deg_ne_zero D.K N.U (W w).1.w
  refine ⟨F, fun x => ?_, ?_⟩
  · have e := val y.V.inc (x / deg D.K N.U (W w).1.w)
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 f0)] at e
    rw [← e, k.map (k.atN o.upper fun a => o.fst a ▸ m _)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => by by_cases h : α (β a) = w <;> simp [h, deg_placeAboveAuxiliaryPrime, o.fst])
  rw [r, (k.mono le').split le s m t w u, ← pow_mul]
  refine congrArg _ (mul_right_cancel₀ f0 ?_)
  rw [mul_assoc, hc, mul_comm, Subgroup.relIndex_mul_relIndex _ L.U.toSubgroup _ le' le, ← o.card_fibre (galois (B := layerOmega D) (le'.trans le)) w,
    deg_mul (B := layerOmega D) (le'.trans le), ω, one_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
end Ok
end ArtinSoluble.L.SliceTheory.SlicePurityHypotheses
