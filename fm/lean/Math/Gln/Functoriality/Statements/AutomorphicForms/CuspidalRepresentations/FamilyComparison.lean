import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R
namespace RepresentationFamilyDictionary
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ}

theorem rep_ext {π π' : AutomorphicRepresentation.Rep F n} (hV : π.V = π'.V) (hW : π.W = π'.W) : π = π' := by
  cases π; cases π'; cases hV; cases hW; rfl

theorem rep_eq {π π' : AutomorphicRepresentation.Rep F n} (h : π.Cuspidal) (h' : π'.Cuspidal) (hV : π.V = π'.V) : π = π' :=
  rep_ext hV (h.2.1.trans h'.2.1.symm)

theorem form_of (hc : AutomorphicRepresentation.Checks) (π : AutomorphicRepresentation.Rep F n) (h : IsUnitaryCuspidal π) :
    ∃ f : Form F, f.n = n ∧ ∀ v a, π.HasSatakeParameters v a → Sat v f.φ a := by
  have H := (hc.2.1 F).1 n π h.1 h.2
  obtain ⟨f, hf, h0, hs⟩ := H.2.2
  exact ⟨⟨n, h.1.1, f, H.1 f hf h0⟩, rfl, hs⟩

theorem sat_unique (k : TransferCuspidality.CuspidalityInputs) (hc : AutomorphicRepresentation.Checks) {π : AutomorphicRepresentation.Rep F n} (h : IsUnitaryCuspidal π) {v : Pl F} {a a' : Multiset ℂ}
    (ha : π.HasSatakeParameters v a) (ha' : π.HasSatakeParameters v a') : a = a' := by
  obtain ⟨f, -, hf⟩ := form_of hc π h
  exact (k.ops F).2.1 f v a a' (hf v a ha) (hf v a' ha')

theorem par_exists (hc : AutomorphicRepresentation.Checks) (π : AutomorphicRepresentation.Rep F n) (h : IsUnitaryCuspidal π) : ∃ a, Par π a := by
  have H := ((hc.2.1 F).1 n π h.1 h.2).2.1
  refine ⟨fun v => if h : ∃ a, π.HasSatakeParameters v a then h.choose else 0, H.mono fun v hv => ?_⟩
  simp only [dif_pos hv]
  exact hv.choose_spec

theorem par_rank {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (h : Par π a) : Rank a n := h.mono fun _ hv => hv.1

theorem same_rank (k : TransferCuspidality.CuspidalityInputs) {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'} {a a' : TransferCuspidality.Fam F} (h : Par π a) (h' : Par π' a')
    (hi : TransferCuspidality.Iso a a') : n = n' :=
  (k.dec F).rankU a n n' (par_rank h) ((h'.and hi).mono fun v hv => by rw [hv.2]; exact hv.1.1)

theorem par_iso (k : TransferCuspidality.CuspidalityInputs) (hc : AutomorphicRepresentation.Checks) {π : AutomorphicRepresentation.Rep F n} {a a' : TransferCuspidality.Fam F} (h : IsUnitaryCuspidal π) (ha : Par π a) :
    Par π a' ↔ TransferCuspidality.Iso a a' := by
  constructor
  · intro ha'
    exact (ha.and ha').mono fun v hv => sat_unique k hc h hv.1 hv.2
  · intro hi
    exact (ha.and hi).mono fun v hv => by rw [← hv.2]; exact hv.1

theorem eq_of_par (hc : AutomorphicRepresentation.Checks) {π π' : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (h : π.Cuspidal) (h' : π'.Cuspidal)
    (ha : Par π a) (ha' : Par π' a) : π = π' :=
  rep_eq h h' (hc.2.2.1 F n π π' h h' ((ha.and ha').mono fun v hv => ⟨a v, hv.1, hv.2⟩))

theorem comm_one {A : Type} [CommRing A] (x y : GL (Fin 1) A) : x * y = y * x := by
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply, mul_comm]

theorem orbit_one (v : Pl F) (t : GL (Fin 1) (v.adicCompletion F)) :
    MulAction.orbit (KO v 1) (t : _ ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    rw [Set.mem_singleton_iff]
    show ((k.val * t : GL (Fin 1) (v.adicCompletion F)) : _ ⧸ KO v 1) = _
    rw [comm_one, QuotientGroup.eq]
    simp
  · rintro rfl
    exact MulAction.mem_orbit_self _

theorem hecke_one (v : Pl F) (t : GL (Fin 1) (v.adicCompletion F)) : hecke v t (1 : AdelicFunction F 1) = 1 := by
  funext g
  unfold hecke
  rw [orbit_one, finsum_mem_singleton]
  rfl

theorem sat_one {π : AutomorphicRepresentation.Rep F 1} (h : π.Cuspidal) (h1 : (1 : AdelicFunction F 1) ∈ π.V) (v : Pl F) : π.HasSatakeParameters v {1} := by
  refine ⟨rfl, 1, h1, ?_, ?_, ?_⟩
  · rw [h.2.1, Submodule.mem_bot]
    intro h0
    exact one_ne_zero (congrFun h0 1)
  · intro k _
    rfl
  · intro ϖ _ i hi
    rw [hecke_one]
    have : (((√(q v) : ℂ) ^ (i * (1 - i)) * ({1} : Multiset ℂ).esymm i)) = 1 := by
      interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [this, one_smul, sub_self]
    exact Submodule.zero_mem _

theorem exists_one (hc : AutomorphicRepresentation.Checks) : ∃ π : AutomorphicRepresentation.Rep F 1, IsUnitaryCuspidal π ∧ (1 : AdelicFunction F 1) ∈ π.V := by
  obtain ⟨π, h, hV⟩ := ((hc.2.2.2 F).2 (Submodule.span ℂ {(1 : AdelicFunction F 1)})).2
    ⟨1, continuous_const, fun _ => rfl, by congr 2⟩
  have hm : (1 : AdelicFunction F 1) ∈ π.V := hV ▸ Submodule.mem_span_singleton_self _
  refine ⟨π, ⟨h, fun z => ⟨1, by simp, fun φ hφ => ?_⟩⟩, hm⟩
  rw [hV, Submodule.mem_span_singleton] at hφ
  obtain ⟨c, rfl⟩ := hφ
  have : rt (blockScalarDiagonal 1 z) (c • (1 : AdelicFunction F 1)) = c • (1 : AdelicFunction F 1) := rfl
  rw [this, one_smul, sub_self]
  exact Submodule.zero_mem _

theorem one_iff (k : TransferCuspidality.CuspidalityInputs) (hc : AutomorphicRepresentation.Checks) {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (h : IsUnitaryCuspidal π) (ha : Par π a) :
    IsOne π ↔ TransferCuspidality.Iso a triv := by
  constructor
  · rintro ⟨rfl, h1⟩
    exact (par_iso k hc h ha).1 (Eventually.of_forall fun v => sat_one h.1 h1 v)
  · intro hi
    obtain ⟨π₀, h₀, h1⟩ := exists_one (F := F) hc
    have hp₀ : Par π₀ triv := Eventually.of_forall fun v => sat_one h₀.1 h1 v
    obtain rfl := same_rank k ha hp₀ hi
    have hp : Par π triv := (par_iso k hc h ha).2 hi
    rw [eq_of_par hc h.1 h₀.1 hp hp₀]
    exact ⟨rfl, h1⟩

theorem temperedAE_iff_isTemperedFamily (k : TransferCuspidality.CuspidalityInputs) (hc : AutomorphicRepresentation.Checks) {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (h : IsUnitaryCuspidal π) (ha : Par π a) :
    π.RepTemperedAlmostEverywhere ↔ IsTemperedFamily₂ a := by
  constructor
  · intro ht
    exact (ht.and ha).mono fun v hv => by
      obtain ⟨⟨b, hb, hz⟩, hs⟩ := hv
      rw [sat_unique k hc h hs hb]
      exact hz
  · intro ht
    exact (ht.and ha).mono fun v hv => ⟨a v, hv.2, hv.1⟩

theorem exponent_zero_iff_unitary₂ (π : AutomorphicRepresentation.Rep F n) : π.HasCentralExponent₃ 0 ↔ π.Unitary := by
  simp [AutomorphicRepresentation.Rep.HasCentralExponent₃, AutomorphicRepresentation.Rep.Unitary]

end RepresentationFamilyDictionary
open RepresentationFamilyDictionary

theorem rd0 : TransferCuspidality.CuspidalityInputs → AutomorphicRepresentation.Checks → TransferCuspidality.R.SatakeFamilyBasics := fun k hc F _ _ =>
  { ex := fun n π h => by
      obtain ⟨a, ha⟩ := par_exists hc π h
      obtain ⟨f, -, hf⟩ := form_of hc π h
      exact ⟨a, ha, ⟨f, ha.mono fun v hv => hf v _ hv⟩, par_rank ha⟩
    form := fun n π h => form_of hc π h
    up := fun n a ⟨f, hf⟩ hr => by
      obtain rfl : f.n = n := (k.dec F).rankU a _ _ ((k.dec F).rankP f a hf) hr
      obtain ⟨π, h1, h2, h3⟩ := (hc.2.1 F).2 f
      exact ⟨π, ⟨h1, h2⟩, hf.mono fun v hv => h3 v _ hv⟩
    uniq := fun n π a a' h ha => par_iso k hc h ha
    same := fun n n' π π' a a' h h' ha ha' => by
      constructor
      · rintro ⟨rfl, hV⟩
        obtain rfl := rep_eq h.1 h'.1 hV
        exact (par_iso k hc h ha).1 ha'
      · intro hi
        obtain rfl := same_rank k ha ha' hi
        have hp : Par π a' := (par_iso k hc h ha).2 hi
        exact ⟨rfl, congrArg AutomorphicRepresentation.Rep.V (eq_of_par hc h.1 h'.1 hp ha')⟩
    eq := fun n π π' a h h' ha ha' => eq_of_par hc h.1 h'.1 ha ha'
    temp := fun n π a h ha => temperedAE_iff_isTemperedFamily k hc h ha
    one := fun n π a h ha => one_iff k hc h ha
    expo := fun n π => exponent_zero_iff_unitary₂ π }

end TransferCuspidality.R
