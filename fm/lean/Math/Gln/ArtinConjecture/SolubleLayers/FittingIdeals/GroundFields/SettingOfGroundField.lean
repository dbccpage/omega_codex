import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.Axis
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ProPKernel
noncomputable section
namespace ArtinSoluble.R.Construct
variable {p : ℕ} [hp : Fact p.Prime]

namespace Ground
variable (G : Ground p)

def up (H : Subgroup GQ) (h : G.K1 ≤ H) : LimitField p :=
  ⟨H.comap (toAbsoluteGalois p).toMonoidHom, (Subgroup.isOpen_mono h G.K1_open).preimage (toAbsoluteGalois p).continuous⟩
@[simp] theorem mem_up {H h} {g : 𝔾 p} : g ∈ G.up H h ↔ toAbsoluteGalois p g ∈ H := .rfl

structure Lifts (X : G.Axis) where
  (c σ : 𝔾 p)
  m : ZMod p → Fin X.d → ℤ_[p]
  c_eq : G.c⁻¹ * toAbsoluteGalois p c ∈ G.K1
  σ_K : toAbsoluteGalois p σ ∈ G.K
  ω_σ : G.ω (toAbsoluteGalois p σ) = -1
  rot_σ : G.rot (toAbsoluteGalois p σ) = 0
  c_sq : c * c ∈ proPKer p (G.up G.K1 le_rfl).toSubgroup
  σ_sq : σ * σ ∈ proPKer p (G.up G.K1 le_rfl).toSubgroup
  comm : c * σ * c⁻¹ * σ⁻¹ ∈ proPKer p (G.up G.K1 le_rfl).toSubgroup
  gauge_σ : ∀ j, X.gauge m j (toAbsoluteGalois p σ) = 0
  gauge_c : ∀ j, ∀ g ∈ G.K, X.gauge m j (toAbsoluteGalois p c * g * (toAbsoluteGalois p c)⁻¹) = -X.gauge m (-j) g

theorem c_facts {c : GQ} (h : G.c⁻¹ * c ∈ G.K1) :
    c ∈ G.F ∧ c ∈ G.L ∧ G.η c = -1 ∧ epsBar p c = -1 ∧ G.ω c = -1 ∧ G.rot c = 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k ∈ G.K1, c = G.c * k := ⟨_, h, by simp⟩
  obtain ⟨a, b, c⟩ := G.mem_K1.1 hk
  obtain ⟨d, e, f, g⟩ := G.mem_K.1 a
  exact ⟨mul_mem G.c_F d, mul_mem G.c_L e, by simp [f, G.η_c], by simp [g, G.eps_c], by simp [b, G.ω_c],
    by simp [G.rot_mul _ G.c_F _ d, c, G.rot_c]⟩

def ConjugationFixedField : Subgroup GQ := G.F ⊓ (G.L ⊓ (epsBar p).eqLocus ((Units.map (Int.castRingHom (ZMod p)).toMonoidHom).comp G.η))

theorem mem_conjugationFixedField {g : GQ} : g ∈ G.ConjugationFixedField ↔ g ∈ G.F ∧ g ∈ G.L ∧ (G.η g = 1 ∧ epsBar p g = 1 ∨ G.η g = -1 ∧ epsBar p g = -1) := by
  refine and_congr_right' (and_congr_right' ?_)
  change epsBar p g = Units.map (Int.castRingHom (ZMod p)).toMonoidHom (G.η g) ↔ _
  rcases Int.units_eq_one_or (G.η g) with e | e <;> simp [e, Units.map_neg_one]

theorem ground_le_conjugationFixedField : G.K ≤ G.ConjugationFixedField := fun g h => by rw [G.mem_K] at h; rw [mem_conjugationFixedField]; tauto

theorem nonempty_lifts (X : G.Axis) : Nonempty (G.Lifts X) := by
  obtain ⟨s, s1, s2, s3⟩ := G.onto 0 (-1)
  obtain ⟨c, σ, h1, h2, h3, h4, h5⟩ := exists_lifts (G.up G.K1 le_rfl) (hp.out.odd_of_ne_two G.p_ne_two)
    (H := (G.ConjugationFixedField ⊓ G.TotallyRealCompositum).comap (toAbsoluteGalois p).toMonoidHom) (a := ofAbsGaloisRat p G.c) (b := ofAbsGaloisRat p s)
    (fun x hx => ⟨G.ground_le_conjugationFixedField (G.K1_le_K hx), (G.K1_le_M hx).1⟩)
    (fun g hg x hx => by simpa using G.conj_K1 (g := toAbsoluteGalois p g) (h := toAbsoluteGalois p x) hg.2.1 hx)
    (fun x hx => by
      obtain ⟨a, b, c⟩ := (G.mem_conjugationFixedField (g := toAbsoluteGalois p x)).1 hx.1
      rw [mem_up, map_mul]
      exact G.mem_K1.2 ⟨G.mem_K.2 ⟨mul_mem a a, mul_mem b b, by rcases c with c | c <;> simp [c]⟩, by simp,
        (G.TotallyRealCompositum.mul_mem hx.2 hx.2).2⟩)
    (by
      change toAbsoluteGalois p _ ∈ G.ConjugationFixedField ⊓ G.TotallyRealCompositum
      rw [toAbsGaloisRat_ofAbsGaloisRat]; exact ⟨G.mem_conjugationFixedField.2 ⟨G.c_F, G.c_L, .inr ⟨G.η_c, G.eps_c⟩⟩, G.conjugation_mem_totallyRealCompositum⟩)
    (by
      change toAbsoluteGalois p _ ∈ G.ConjugationFixedField ⊓ G.TotallyRealCompositum
      rw [toAbsGaloisRat_ofAbsGaloisRat]; exact ⟨G.ground_le_conjugationFixedField s1, G.K_le_F s1, s2⟩)
  simp only [mem_up, map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat] at h1 h2
  obtain ⟨c1, -, c2, -, c3, c4⟩ := G.c_facts h1
  obtain ⟨a, b, d⟩ := G.mem_K1.1 h2
  have σ1 : toAbsoluteGalois p σ ∈ G.K := by simpa using mul_mem s1 a
  have σ2 : G.ω (toAbsoluteGalois p σ) = -1 := by rw [map_mul, map_inv, inv_mul_eq_one] at b; rw [← b, s3]
  have σ3 := ((G.rot_inv_mul (G.K_le_F s1) (G.K_le_F σ1)).1 d).trans s2
  have kill : ∀ x ∈ proPKer p (G.up G.K1 le_rfl).toSubgroup, ∀ j, X.raw j (toAbsoluteGalois p x) = 0 := fun x hx j =>
    have hle := proPKer_le (p := p) (H := (G.up G.K1 le_rfl).toSubgroup) (G.up G.K1 le_rfl).isOpen
    map_N_of_le (G.up G.K1 le_rfl) hle ((X.isChar_K1_raw j).hom.comp ⟨(toAbsoluteGalois p).toMonoidHom.subgroupComap G.K1,
      ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩) (x := ⟨x, hle hx⟩) hx
  obtain ⟨m, m1, m2⟩ := X.exists_gauge c1 c2 σ1 (by simp [act, c3, c4]) (by simp [act, σ2, σ3])
    (by simpa using kill _ h3) (by simpa using kill _ h4)
  exact ⟨⟨c, σ, m, h1, σ1, σ2, σ3, h3, h4, h5, m1, m2⟩⟩

theorem not_dvd : ¬ p ∣ G.K.relIndex G.F := fun h => by
  have : (G.K.subgroupOf G.F).Normal := ⟨fun x hx g => G.conj_K g.2 hx⟩
  have := G.K.quotient_finite_of_isOpen (Subgroup.isOpen_mono G.K1_le_K G.K1_open)
  have : G.K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G.F ⧸ G.K.subgroupOf G.F) p h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h1, h2⟩ := orderOf_eq_prime_iff.1 hx
  obtain ⟨-, a, b, c⟩ := (G.mem_K (g := (x : GQ) ^ p)).1 ((QuotientGroup.eq_one_iff (x ^ p)).1 h1)
  refine h2 ((QuotientGroup.eq_one_iff x).2 ((G.mem_K (g := x)).2 ⟨x.2, G.L_pow x x.2 a, ?_, ?_⟩))
  · rwa [map_pow, Int.units_pow_eq_pow_mod_two, Nat.odd_iff.1 (hp.out.odd_of_ne_two G.p_ne_two), pow_one] at b
  · rw [map_pow] at c
    exact Units.ext ((ZMod.pow_card _).symm.trans (congrArg Units.val c))

omit hp in
theorem isComplexConjugation_conj₂ (g : 𝔾 p) : GQ.IsComplexConjugation (toAbsoluteGalois p (g * complexConjugation p * g⁻¹)) :=
  Setting.Aux.isComplexConjugation_iff.2 ⟨toAbsoluteGalois p g, by simp [complexConjugation]⟩

theorem exists_v {w : Place p} (hw : w ∈ pPlaces p) : ∃ v : QPlace, v.char = p ∧ w.D.map (toAbsoluteGalois p).toMonoidHom = v.D := by
  obtain ⟨v, hv, -, hD, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
  exact ⟨v, Filter.Germ.const_inj.1 (hv.symm.trans hw), SetLike.ext' hD.image_eq⟩

theorem inertia_K1 {w : Place p} {x : 𝔾 p} (hx : x ∈ w.I) (hF : toAbsoluteGalois p x ∈ G.F) : toAbsoluteGalois p x ∈ G.K1 := by
  by_cases hf : w.IsFixed
  · obtain ⟨v, -, -, -, hI, -⟩ := hf.exists_qPlace
    exact G.unram v ⟨hI.mapsTo hx, hF⟩
  · rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hf hx]; exact one_mem _

theorem ofQ_mem : Place.ofQ p G.v ∈ pPlaces p := (Place.char_ofSeq _).trans (by rw [G.v_char]; rfl)

def imagQuad : ImagQuad p where
  E := G.up G.η.ker fun _ h => G.η_K (G.K1_le_K h)
  fixed g h := (congrArg G.η h).trans (map_one _)
  index_eq := (Subgroup.index_comap_of_surjective _ (f := (toAbsoluteGalois p).toMonoidHom) toAbsGaloisRat_surjective).trans
    (Subgroup.index_eq_two_iff.2 ⟨G.c, fun x => by rcases Int.units_eq_one_or (G.η x) with e | e <;> simp [e, G.η_c]⟩)
  complex g h := absurd ((G.cx _ (isComplexConjugation_conj₂ g)).2.2.1.symm.trans h) (by decide)
  v := Place.ofQ p G.v
  v_mem := G.ofQ_mem
  split x hx := let ⟨v, hv, e⟩ := exists_v G.ofQ_mem; G.η_split v hv (e.le ⟨x, hx, rfl⟩)

theorem K1_le_Kω : G.K1 ≤ G.K ⊓ G.ω.ker := fun _ h => ⟨(G.mem_K1.1 h).1, (G.mem_K1.1 h).2.1⟩

theorem proPKer_mono {H h} : proPKer p (G.up G.K1 le_rfl).toSubgroup ≤ proPKer p (G.up H h).toSubgroup :=
  le_iInf₂ fun _ hU => N_le_of_isGalPExt (G.up G.K1 le_rfl) (U := (G.up H h).toSubgroup)
    ((proPKer_le (G.up G.K1 le_rfl).isOpen).trans fun _ hx => h hx) hU

def setting (X : G.Axis) (Y : G.Lifts X) {R : Set (Place p)} (hR : G.IsPatching R) : Setting p where
  seven_le := G.seven_le
  E := G.imagQuad
  F := G.up G.F G.K1_le_F
  K := G.up G.K G.K1_le_K
  Kω := G.up _ G.K1_le_Kω
  K1 := G.up G.K1 le_rfl
  Kc := G.up G.ConjugationFixedField (G.K1_le_K.trans G.ground_le_conjugationFixedField)
  ω := G.ω.comp (toAbsoluteGalois p).toMonoidHom
  rot g := G.rot (toAbsoluteGalois p g)
  c := Y.c
  σ := Y.σ
  R := R
  d := X.d
  ξ j g := .ofAdd (X.gauge Y.m j (toAbsoluteGalois p g))
  K1_fixed g h := by simp [h]
  F_real g := (G.cx _ (isComplexConjugation_conj₂ g)).1
  K_galois := ⟨fun _ h => G.K_le_F h, fun g hg x hx => by simpa using G.conj_K (g := toAbsoluteGalois p g) (h := toAbsoluteGalois p x) hg hx⟩
  not_dvd_relIndex := by
    change ¬ p ∣ (G.K.comap _).relIndex (G.F.comap _)
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (f := (toAbsoluteGalois p).toMonoidHom) toAbsGaloisRat_surjective]
    exact G.not_dvd
  K_le_E _ h := G.η_K h
  eps_K _ h := congrArg Units.val (G.mem_K.1 h).2.2.2
  rot_mul g hg h hh := by rw [map_mul]; exact G.rot_mul _ hg _ hh
  mem_Kω := .rfl
  mem_K1 := G.mem_K1.trans and_assoc.symm
  mem_Kc {g} := by
    obtain ⟨a, b, c, d, -⟩ := G.c_facts Y.c_eq
    simp only [mem_up, mem_conjugationFixedField, G.mem_K, map_mul, map_inv, c, d, Subgroup.mul_mem_cancel_left _ (inv_mem a),
      Subgroup.mul_mem_cancel_left _ (inv_mem b), inv_mul_eq_iff_eq_mul, mul_one, and_or_left]
  rot_surj a := by
    obtain ⟨g, a, b, c⟩ := G.onto a 1
    exact ⟨ofAbsGaloisRat p g, by simp [a, c], by simp [b]⟩
  K1_unram _ _ hx := G.inertia_K1 hx.1 hx.2
  K1_split w hw x hx := let ⟨v, hv, e⟩ := exists_v hw; G.split v hv ⟨e.le ⟨x, hx.1, rfl⟩, hx.2⟩
  le_locDeg w hw := by
    obtain ⟨v, hv, e⟩ := exists_v hw
    change _ ≤ (G.K.comap _).relIndex _
    rw [Subgroup.relIndex_comap, e]
    exact (G.locDeg v hv).trans (congrArg Subgroup.index (Subgroup.ext (H := G.F.subgroupOf v.D) (K := G.K.subgroupOf v.D)
      fun x => ⟨fun h => G.K1_le_K (G.split v hv ⟨x.2, h⟩), fun h => G.K_le_F h⟩)).le
  c_mem_F := (G.c_facts Y.c_eq).1
  c_notMem_E h := absurd ((G.c_facts Y.c_eq).2.2.1.symm.trans h) (by decide)
  eps_c := by
    have h1 := eps_N (G.up G.K1 le_rfl) (fun _ h => congrArg Units.val (G.mem_K.1 (G.K1_le_K h)).2.2.2) Y.c_sq
    have h2 : PadicInt.toZMod (eps p Y.c : ℤ_[p]) = -1 := congrArg Units.val (G.c_facts Y.c_eq).2.2.2.1
    refine neg_eq_iff_eq_neg.1 (Units.ext (TorusCoord.sqrt_unique G.p_ne_two (by simp [h2]) (by simp) ?_))
    simpa [pow_two] using congrArg Units.val h1
  ω_c := (G.c_facts Y.c_eq).2.2.2.2.1
  rot_c := (G.c_facts Y.c_eq).2.2.2.2.2
  c_central g hg := by
    obtain ⟨a, b, -⟩ := G.c_facts Y.c_eq
    rw [mem_up] at hg
    simp only [mem_up, G.mem_K, map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel, and_true]
    exact ⟨mul_mem (mul_mem (mul_mem a hg) (inv_mem a)) (inv_mem hg),
      by simpa [mul_assoc] using mul_mem b (G.L_normal _ hg _ (inv_mem b))⟩
  Kc_totallyComplex g h := (G.cx _ (isComplexConjugation_conj₂ g)).2.1 h.2.1
  σ_mem_K := Y.σ_K
  ω_σ := Y.ω_σ
  rot_σ := Y.rot_σ
  c_sq := G.proPKer_mono Y.c_sq
  σ_sq := G.proPKer_mono Y.σ_sq
  c_comm_σ := G.proPKer_mono Y.comm
  R_primeSet := hR.primeSet
  R_split w hw x hx := (hR.split w hw x hx.1 hx.2).1
  R_deep w hw := by
    obtain ⟨φ, h⟩ := w.exists_isFrob (G.up G.K G.K1_le_K)
    exact (h.isDeep_iff (hR.tame w hw)).2 (hR.split w hw φ h.mem_D (G.K_le_F h.mem)).2
  R_good' w hw := by
    obtain ⟨x, hx, hK, -, hgen⟩ := hR.refl w hw
    obtain ⟨g, a, h1, h2, h3, h4, h5⟩ := G.exists_chars le_top G.v_char (n := 1) (by simp)
    simp only [top_inf_eq] at h1 h3 h4
    refine ⟨⟨x, hK⟩, hx, fun e => hgen (a 0) (h3 0) (fun c => h4 0 c trivial) ⟨g 0, h1 0, fun e => (h2 0 0).1 e rfl⟩ ?_⟩
    refine toTor_eq_one.1 e (fun y => a 0 (toAbsoluteGalois p y)) ⟨(h3 0).cont.comp_continuous
      ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) fun y => G.η_K y.2, fun y z => ?_, fun u hu y hy => ?_, fun y z e => ?_⟩
    · rw [Subgroup.coe_mul, map_mul]; exact (h3 0).mul _ (G.η_K y.2) _ (G.η_K z.2)
    · rcases Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia hu hy with e | ⟨z, hz, e⟩
      · rw [e, (h3 0).one]
      · exact h5 0 z (fun s _ e => hz (by rw [← e, QPlace.char_smul, G.v_char])) _ e
    · rw [e, map_mul, map_mul, map_inv]; exact h4 0 _ trivial (G.c_facts Y.c_eq).2.2.1 _ (G.η_K y.2)
  R_ω w hw φ hφ := (Int.units_eq_one_or _).resolve_left fun e => by
    obtain ⟨x, hx, hK, h, -⟩ := hR.refl w hw
    exact absurd (h.symm.trans (hφ.D_le (H := (G.up _ G.K1_le_Kω).toSubgroup) (G.up _ G.K1_le_Kω).isClosed
      (fun y hy => G.K1_le_Kω (G.inertia_K1 hy.1 (G.K_le_F hy.2))) ⟨hφ.mem, e⟩ ⟨hx, hK⟩).2) (by decide)
  le_d := X.le_d
  ξ_continuousOn j := continuous_ofAdd.comp_continuousOn
    ((X.gauge_cont Y.m j).comp (toAbsoluteGalois p).continuous.continuousOn fun _ h => h)
  ξ_mul' j g hg h hh := by
    rw [mem_up] at hg hh
    rw [map_mul, X.gauge_mul _ (G.K_le_F hg) (G.K_le_F hh), G.η_K hg, Units.val_one, one_smul]; rfl
  ξ_σ := Y.gauge_σ
  ξ_c j g hg := by rw [map_mul, map_mul, map_inv]; exact Y.gauge_c j _ hg
  ξ_unram j w hw g hg hK := by
    have h1 := G.inertia_K1 hg (G.K_le_F hK)
    rw [X.gauge_K1 _ h1, ofAdd_eq_one]
    rcases Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia hw hg with e | ⟨z, hz, e⟩
    · rw [e, (X.isChar_K1_raw j).one]
    · rw [X.raw_eq_conj_of_mem_K1 h1]
      exact X.small.unram ((G.t j)⁻¹ • z) (fun h => hz (by simpa using X.char _ h)) _
        (QPlace.mem_I_smul.2 (by simpa [mul_assoc] using e)) (G.t_conj_K1 h1 j)
  ξ_open := by
    obtain ⟨m, h⟩ := X.open_image
    refine ⟨m, fun y => ?_⟩
    obtain ⟨g, hg, ⟨x, -, e⟩, h⟩ := h fun j => (y j).toAdd
    refine ⟨ofAbsGaloisRat p g, by simpa using hg, ?_, fun j => ?_⟩
    · change Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p _) = 1
      rw [toAbsGaloisRat_ofAbsGaloisRat, e]; simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    · rw [toAbsGaloisRat_ofAbsGaloisRat, X.gauge_K1 _ hg, h]; rfl

end Ground
end ArtinSoluble.R.Construct
