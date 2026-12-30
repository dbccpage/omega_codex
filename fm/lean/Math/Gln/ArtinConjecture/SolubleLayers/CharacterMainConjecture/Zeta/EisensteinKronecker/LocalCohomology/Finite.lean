import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Sections
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AcyclicTorsion
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
open CechFormalProperties
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {x y : n → k} {L : Submodule ℤ (n × X.Φ → ℂ)} {H H' : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ θ' G : (n × X.Φ → ℂ) → ℂ}
  {U : ChartCandidate (n × X.Φ)} {s t w : List (ChartCandidate (n × X.Φ))} {F F' : Fn (n × X.Φ)} {S T : Set (ChartCandidate (n × X.Φ))}
local notation "𝐞" => Z.K.emb X.Φ
variable {c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ)}

variable (N L x T) in
structure Wide : Prop where
  fin : T.Finite
  ch : ∀ U ∈ T, IsChart X N U
  lev : IsLev X N L
  tube : ∀ z, ¬ X.IsConn L (z - x) → ∃ U ∈ T, 𝐞 z ∈ chartTube U
  gen : ∀ z, z - 𝐞 x ∉ L → ∃ U ∈ T, z ∈ gn U

variable (N T) in
structure Cover : Prop where
  fin : T.Finite
  ch : ∀ U ∈ T, IsChart X N U
  tube : ∀ z, ∃ U ∈ T, 𝐞 z ∈ chartTube U
  gen : ∀ z, ∃ U ∈ T, z ∈ gn U

theorem ev_family (fin : T.Finite) (ch : ∀ U ∈ T, IsChart X N U) : ∀ᶠ L in smallLevelLattices X n N, ∃ c : T → Chart X.ι L,
    (∀ i, ix (c i) = i) ∧ (∀ i, (c i).tube.Nonempty) ∧ (∀ i, (c i).gen = gn i.1) ∧ ∀ i, (c i).tube = chartTube i.1 := by
  filter_upwards [ev_lev, fin.eventually_all.2 fun U h => ev_chart (ch U h)] with L hL h
  choose c e ne using fun i : T => h i i.2
  exact ⟨c, e, ne, fun i => congrArg gn (e i), fun i => by rw [← e, tub_ix_eq_tube hL.tors]⟩

theorem in_map {s : List T} (h : s.length = r) : IsListOfLengthIn T r (s.map Subtype.val) := ⟨by simpa, List.forall_mem_map.2 fun i _ => i.2⟩
theorem IsListOfLengthIn.lift (h : IsListOfLengthIn T r s) : ∃ t : List T, t.length = r ∧ t.map Subtype.val = s := ⟨s.attachWith _ h.2, by simpa using h.1, List.attachWith_map_subtype_val _⟩

theorem exists_map {A : Type} [Nonempty A] (b : List T → A) : ∃ b' : List (ChartCandidate (n × X.Φ)) → A, (fun s => b' (s.map Subtype.val)) = b :=
  (List.map_injective_iff.2 Subtype.val_injective).surjective_comp_right b

theorem coe_cob (f : List (ChartCandidate (n × X.Φ)) → (n × X.Φ → ℂ) → ℂ) (s) : (↑(cob f s) : Fn (n × X.Φ)) = cob (fun t => (f t : Fn (n × X.Φ))) s :=
  map_cob (Germ.coeAddHom _) f s

theorem Wide.depth (o : Fin d ≃ n × X.Φ) (hT : Wide N x L T) (hw : Good X N w) (hr : r < d) {a : ℂ} (a0 : a ≠ 0)
    (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ sec X N y (w ++ s)) (z : ∀ s, IsListOfLengthIn T (r + 1) s → ∃ F ∈ sec X N y (w ++ s), cob c s = a • F) :
    ∃ e : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), (∀ s, IsListOfLengthIn T r s → e s ∈ sec X N y (w ++ s)) ∧
      Bd T (fun s => sec X N y (w ++ s)) r fun s => c s - a • e s := by
  have gd {r s} (h : IsListOfLengthIn T r s) := hw.append (h.ch hT.ch)
  choose! f f1 f2 using fun s (h : IsListOfLengthIn T r s) => exists_rep (gd h).2 (hc s h)
  obtain ⟨L', ⟨hL, c₀, m⟩, ⟨u, -, ne, ug, ut⟩, hf⟩ := (hw.ev.and <| (ev_family hT.fin hT.ch).and <|
    (finite_in hT.fin r).eventually_all.2 fun s h => ev_bundle (gd h) (f1 s h)).exists
  obtain ⟨χ, hχ⟩ := exists_chr hL.tors y
  obtain ⟨R, hR⟩ := exists_reps hL.1 hT.lev.1
  have ex := X.exactAt_chart hL.1 c₀ u ne (R.map (addLeftEmbedding x)) (fun z => by
    by_cases h : X.IsConn L (z - x)
    · obtain ⟨v, h1, h2⟩ := conn_lift hL.1 hT.lev.1 h
      obtain ⟨v', h3, h4⟩ := hR v h1
      exact .inr ⟨_, Finset.mem_map_of_mem _ h3, by simpa [← sub_sub] using conn_add hL.1 h2 h4⟩
    · obtain ⟨U, h1, h2⟩ := hT.tube z h
      exact .inl ⟨⟨U, h1⟩, by rwa [ut]⟩) χ a (.inr <| hr.trans_eq (Fin.equiv_iff_eq.1 ⟨o.trans (X.ord n).symm⟩)) a0
  have ma (V : ChartCandidate (n × X.Φ) → Set (n × X.Φ → ℂ)) (s : List T) : meet V w ∩ meet (fun i => V i.1) s = meet V (w ++ s.map Subtype.val) := by
    rw [← meet_map (U := V) Subtype.val]; exact Set.ext fun _ => List.forall_mem_append.symm
  simp only [m.gen, m.tube, ug, ut, ma] at ex
  obtain ⟨b, b1, b2⟩ := ex (fun s => f (s.map Subtype.val)) (fun s l => hf _ (in_map l) χ hχ) fun s l => by
    have h := in_map l
    dsimp only
    rw [← cob_map, small_iff (gd h) (cob_mem fun t le e => rep_mono (gd h).2 (by grind) (f1 t (h.face le e))), coe_cob,
      cob_congr fun t le e => f2 t (h.face le e)]
    exact z _ h
  obtain ⟨b, rfl⟩ := exists_map b
  replace b1 (s : List _) (l : s.length + 1 = r) (h : ∀ U ∈ s, U ∈ T) : b s ∈ rep X N y (w ++ s) := by
    obtain ⟨s, e, rfl⟩ := IsListOfLengthIn.lift ⟨rfl, h⟩
    exact rep_of (gd (in_map rfl)) hL hχ (b1 s (e ▸ l))
  choose! e e1 e2 using fun s (h : IsListOfLengthIn T r s) => (small_iff (a := a) (gd h) (sub_mem (f1 s h) (cob_mem (s := s) fun t le e =>
    rep_mono (gd h).2 (by grind) (b1 t (e.trans h.1) fun U m => h.2 U (le m))))).1 (by
      obtain ⟨s, l, rfl⟩ := h.lift
      rw [cob_map]; exact b2 s l)
  exact ⟨e, e1, .of (fun s l h => (b1 s l h).2) fun s h => by rw [← e2 s h, Germ.coe_sub, f2 s h, coe_cob, sub_sub_cancel]⟩

theorem Cover.acyclic (hT : Cover N T) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ sec X N y s) (z : Cyc T r c) :
    Bd T (sec X N y) r (p ^ N • c) := by
  obtain _ | r := r
  · exact Bd.zero.congr (by simp [sec_nil y1 (hc [] (by simp))])
  have p0 := (Fact.out : p.Prime).ne_zero
  choose! f f1 f2 using fun s (h : IsListOfLengthIn T (r + 1) s) => exists_rep (h.ch hT.ch) (hc s h)
  have dv : Dvd X N (p ^ N • y) := fun a => by rw [map_nsmul, mul_comm]; simpa [CechLocalCohomology.norm_p, p0] using y0 a
  obtain ⟨L, hL, int, ⟨u, -, ne, ug, ut⟩, hf⟩ := (ev_lev.and <| (ev_le (eventually_int dv)).and <| (ev_family hT.fin hT.ch).and <|
    (finite_in hT.fin _).eventually_all.2 fun s h => ev_bundle (IsListOfLengthIn.good h hT.ch) (f1 s h)).exists
  obtain ⟨χ, hχ⟩ := exists_chr hL.tors y
  replace int (x) (h : 𝐞 x ∈ L) : chr y x ^ p ^ N = 1 := by rw [← chr_nsmul, chr_int (int x h)]
  obtain ⟨l, l1, l2⟩ := ((chr_ne y1).and_eventually hL.mem).exists
  have := hT.fin.to_subtype
  have ex := X.bundle_torsion hL.1 u ne (fun z => (hT.tube z).elim fun U h => ⟨⟨U, h.1⟩, (ut _).ge h.2⟩)
    (fun z => (hT.gen z).elim fun U h => ⟨⟨U, h.1⟩, (ug _).ge h.2⟩) (y := χ)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ N, by positivity, AddChar.ext _ _ fun ⟨a, h⟩ => by
      obtain ⟨x, rfl⟩ := hL.tors.le (mem_tors h)
      rw [AddChar.pow_apply, hχ, int x h]; rfl⟩) ⟨_, l2⟩ r fun s => f (s.map Subtype.val)
  simp only [ug, ut, ← meet_map (U := gn) Subtype.val, ← meet_map (U := chartTube) Subtype.val, hχ _ l2] at ex
  obtain ⟨b, b1, b2⟩ := ex (fun s l => hf _ (in_map l) χ hχ) fun s l v hv => by
    have h := in_map l
    rw [← cob_map]
    refine eq_of_coe ((cob_mem fun t le e => rep_mono (h.ch hT.ch) le (f1 t (h.face le e))).1 v hv) continuousAt_const ?_
    rw [coe_cob, cob_congr fun t le e => f2 t (h.face le e)]; exact z _ h
  obtain ⟨b, rfl⟩ := exists_map b
  replace b1 (s) (h : IsListOfLengthIn T r s) : b s ∈ rep X N y s := by
    obtain ⟨_ | ⟨i, s⟩, e, rfl⟩ := h.lift
    · rw [show b _ = 0 from b1 _ e]; exact zero_mem _
    · exact rep_of ((in_map (s := i :: s) rfl).good hT.ch) hL hχ (b1 _ e)
  let ζ : complexPadicIntegers X.ι := ⟨chr y l, (X.ι.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, int l l2⟩)).norm_eq_one.le⟩
  obtain ⟨v, hv⟩ := Finset.dvd_sum (s := .range (p ^ N)) fun i _ => sub_dvd_pow_sub_pow ζ 1 i
  replace hv : -(p ^ N : ℂ) = (chr y l - 1) * v := by simpa [ζ, geom_sum_eq l1, int l l2] using congrArg Subtype.val hv
  refine .of (b := fun s => (-v).1 • (b s : Fn (n × X.Φ))) (fun s l h => sec_smul (fun U m => hT.ch U (h U m)) (b1 s ⟨by omega, h⟩).2 (-v).2) fun s h => ?_
  have m : (chr y l - 1) • f s ∈ rep X N y s := ⟨fun z m => ((f1 s h).1 z m).const_smul _, sec_smul (h.ch hT.ch) (f1 s h).2 (ζ - 1).2⟩
  obtain ⟨F, -, e⟩ := (small_iff (a := 0) (h.good hT.ch) (sub_mem m (cob_mem fun t le e => rep_mono (h.ch hT.ch) le (b1 t (h.face le e))))).1 (by
    obtain ⟨s, l, rfl⟩ := h.lift
    rw [cob_map]; exact b2 s l)
  rw [zero_smul, Germ.coe_sub, sub_eq_zero, coe_cob, Germ.coe_smul, f2 s h] at e
  rw [cob_smul, ← e, smul_smul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1; push_cast; linear_combination -hv

theorem ev_frac (hs : ∀ U ∈ s, IsChart X N U) (h : F ∈ sec X N y s) :
    ∀ᶠ m : ℕ in atTop, ∃ θ, IsTheta X N y (m • (s.map Prod.fst).sum) θ ∧ F = ↑(θ / EisensteinKronecker.den s ^ m) := by
  obtain ⟨m, θ, a, rfl⟩ := (mem_sec hs).1 h
  filter_upwards [eventually_ge_atTop m] with l le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_smul, pow_add]
  exact ⟨_, theta_mul a (theta_pow (theta_den hs) l), Germ.coe_eq.2 ((eventually_residual_mem_meet hs).mono fun z h => (mul_div_mul_right _ _ (pow_ne_zero l (mem_meet_iff_den_ne_zero.1 h))).symm)⟩

theorem Cover.exact (hT : Cover N T) (hw : Good X N w) (r : ℕ) : Exact T (fun s => sec X N y (w ++ s)) r := fun c hc z => by
  obtain ⟨l, l0, hl⟩ := ((eventually_ne_atTop 0).and ((finite_in hT.fin r).eventually_all.2 fun s h =>
    ev_frac (hw.append (IsListOfLengthIn.ch h hT.ch)).2 (hc s))).exists
  obtain ⟨L, ⟨hL, c₀, m⟩, u, ui, -, ug, ut⟩ := (hw.ev.and (ev_family hT.fin hT.ch)).exists
  obtain ⟨M, I, g, h1, h2⟩ := X.nullstellensatz hL.tors c₀ (fun i => ⟨_, _, (u i).pol.nsmul l0, (u i).int.pow l⟩)
    (fun z _ => (hT.gen z).elim fun U h => Set.mem_iUnion.2 ⟨⟨U, h.1⟩, pow_ne_zero l ((ug _).ge h.2)⟩) fun z hz => by
      obtain ⟨z, rfl⟩ := hL.tors.le hz.1
      obtain ⟨U, a, b⟩ := hT.tube z
      exact Set.mem_iUnion.2 ⟨⟨U, a⟩, hz.1, by rw [normalisedValue_pow]; simp [((ut ⟨U, a⟩).ge b).2]⟩
  simp only [m.H, m.θ, show ∀ i, (u i).H = i.1.1 ∧ (u i).θ = i.1.2 from fun i => Prod.ext_iff.1 (ui i)] at h1 h2
  refine .of (b := fun s => ∑ i ∈ I, (↑(g i * i.1.2 ^ l / EisensteinKronecker.den w ^ M) : Fn (n × X.Φ)) * c (i.1 :: s)) (fun s e h => sum_mem fun i _ => ?_) fun s h => ?_
  · obtain ⟨θ, a, eq⟩ := hl (i.1 :: s) (e ▸ IsListOfLengthIn.cons ⟨rfl, h⟩ i.2)
    have ch := IsListOfLengthIn.ch ⟨rfl, h⟩ hT.ch
    rw [eq]
    refine (mem_sec (hw.append ch).2).2 ⟨l + M, θ * g i * EisensteinKronecker.den s ^ M, ?_, Germ.coe_eq.2 ?_⟩
    · convert theta_mul (theta_mul a (hL.theta (h1 i))) (theta_pow (theta_den ch) M) using 1
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; module
    filter_upwards [eventually_residual_mem_meet ch, (ok_of_isChart (hT.ch _ i.2)).ne] with z a b
    rw [mem_meet_iff_den_ne_zero] at a
    simp only [den_append, den_cons, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, mul_pow, pow_add]; field_simp
  have : Germ.coeRingHom (residual _) (∑ i ∈ I, g i * i.1.2 ^ l / EisensteinKronecker.den w ^ M) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← h2]
    exact Germ.coe_eq.2 ((eventually_residual_mem_meet hw.2).mono fun z h => mul_inv_cancel₀ (pow_ne_zero M (mem_meet_iff_den_ne_zero.1 h)))
  rw [cob_sum, ← one_mul (c s), ← this, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [cob_mul, ← z.cone i.2 s h]; rfl

theorem exists_tw_ne (hL : tors L = X.M n) (h : IsPol L H) (y : n → k) (z) : ∃ θ, IsThetaAtLevel X L y H θ ∧ θ z ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_tw hL h y
  obtain ⟨θ, m, ne⟩ := h.exists_ne_zero (z + 𝐞 t)
  obtain ⟨q, q0, i⟩ := exists_int hL h m
  exact ⟨_, ht _ i, by simp [shift_apply, q0, ne]⟩

theorem le_rat' {A : Type} [AddCommGroup A] {B : AddSubgroup A} : B ≤ rat B := fun _ h => ⟨1, one_ne_zero, by simpa⟩

theorem bd_of_near (fin : T.Finite) (ch : ∀ U ∈ T, IsChart X N U) (hw : Good X N w) (hc : ∀ s, IsListOfLengthIn T (r + 1) s → c s ∈ sec X N y (w ++ s))
    (h : ∀ z ∈ meet gn w, ∃ e : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), (∀ t, IsListOfLengthIn T r t → e t ∈ mer t z) ∧ ∀ s, IsListOfLengthIn T (r + 1) s → c s - cob e s ∈ near z) :
    Bd T (fun s => rat (sec X N y (w ++ s))) (r + 1) c := by
  classical
  have gd {r s} (h : IsListOfLengthIn T r s) := hw.append (h.ch ch)
  have (r : ℕ) : Fintype {s // IsListOfLengthIn T r s} := (finite_in fin r).fintype
  choose m θ θ1 θ2 using fun s : {s // IsListOfLengthIn T (r + 1) s} => (mem_sec (gd s.2).2).1 (hc s s.2)
  obtain ⟨L, ⟨hL, c₀, m₀⟩, h1, h2⟩ := (hw.ev.and <| (eventually_all.2 fun t : {s // IsListOfLengthIn T r s} => (gd t.2).ev).and <|
    eventually_all.2 fun s => (ev_tw (θ1 s)).and (gd s.2).ev).exists
  have ae {c : Chart X.ι L} (h : c.tube.Nonempty) : ∀ᶠ z in residual _, c.θ z ≠ 0 := (ok_of_isChart (hL.chart h)).ne
  obtain ⟨E, hE, E0⟩ := exists_tw_ne hL.tors c₀.pol (-y) 0
  have fr {s θ} {m : ℕ} (h : ∃ c : Chart X.ι L, IsMeet s c) (t : IsThetaAtLevel X L y (m • (s.map Prod.fst).sum) θ) :
      (↑(E / c₀.θ) : Fn (n × X.Φ)) * ↑(θ / EisensteinKronecker.den s ^ m) ∈ fracs c₀.isAff := by
    obtain ⟨c, hc⟩ := h
    rw [← Germ.coe_mul, div_mul_div_comm, ← hc.θ]
    refine div_mem_fracs _ (ae m₀.ne) ?_ (c₀.int.mul (c.int.pow m)).1 ⟨fun z => (hE.1 z).mul (t.1 z), all_lat hL.tors fun a ha => ?_⟩
      (((ae m₀.ne).and (ae hc.ne)).mono fun z h => mul_ne_zero h.1 (pow_ne_zero m h.2))
    · obtain rfl | ne := eq_or_ne m 0
      exacts [by simpa using c₀.pol, c₀.pol.add (c.pol.nsmul ne)]
    · rw [shift_mul, hc.H, t.2 a ha, hE.2 a ha, smul_mul_smul_comm]; simp [chr, ← Complex.exp_add]
  let M : AddSubgroup ({s // IsListOfLengthIn T (r + 1) s} → Fn (n × X.Φ)) :=
    (AddSubgroup.pi {t | IsListOfLengthIn T r t} fun s => rat (sec X N y (w ++ s))).map (.mk' (fun b s => cob b s.1) fun _ _ => funext fun _ => cob_add)
  suffices (fun s => c s.1) ∈ M from this.elim fun b h => .of (fun s l m => h.1 s ⟨by omega, m⟩) fun s m => (congrFun h.2 ⟨s, m⟩).symm
  refine gaga_mem_of_locally_holomorphic_solution (α := {s // IsListOfLengthIn T r s}) c₀.isAff (ae m₀.ne) M ?_
    (unit_of_ne (θ := E / c₀.θ) (((gen_mem hE.1 E0).and (ae m₀.ne)).mono fun _ h => div_ne_zero h.1 h.2)) _
    (fun s => θ2 s ▸ fr (h2 s).2.2 (h2 s).1) fun z hz => ?_
  · rintro G hG _ ⟨b, hb, rfl⟩
    refine ⟨fun t => (G : Fn (n × X.Φ)) * b t, fun t ht => ?_, funext fun _ => cob_mul _⟩
    obtain ⟨l, l0, f, hf, e⟩ := ((eventually_ne_atTop 0).and (Variety.isReg_eventually c₀.pol c₀.int.1 hG)).exists
    obtain ⟨q, q0, i⟩ := exists_int hL.tors (c₀.pol.nsmul l0) hf
    obtain ⟨q', q1, j⟩ := hb t ht
    refine ⟨q' * q, by positivity, ?_⟩
    dsimp only
    rw [mul_comm _ (b t), ← smul_mul_smul_comm]
    exact sec_mul (gd ht).2 j (sec_mono (gd ht).2 (by simp) ((mem_sec hw.2).2 ⟨l, _, m₀.H ▸ hL.theta i,
      Germ.coe_eq.2 ((ae m₀.ne).mono fun z h => by simp [e z h, m₀.θ, mul_div_assoc])⟩))
  obtain ⟨e, e1, e2⟩ := h z (m₀.gen.le hz)
  have (t : {s // IsListOfLengthIn T r s}) : ∃ γ ∈ sec X N y (w ++ t), (↑(E / c₀.θ) : Fn (n × X.Φ)) * γ ∈ fracs c₀.isAff ∧
      ∃ g : (n × X.Φ → ℂ) → ℂ, AnalyticAt ℂ g z ∧ (g : Fn (n × X.Φ)) * γ = e t := by
    obtain ⟨l, G, an, eq⟩ := isMeromorphicWithPolesAlong_of_mem (fun U m => ok_of_isChart (t.2.ch ch U m)) (e1 t t.2)
    obtain ⟨c, hc⟩ := (h1 t).2
    obtain ⟨f, tw, ne⟩ := exists_tw_ne hL.tors (hc.H ▸ c.pol.nsmul l.add_one_ne_zero) y z
    refine ⟨_, frac_mem (hL.tw tw), fr (h1 t).2 tw, _, ((an.mul (((theta_den hw.2).1 z).pow (l + 1))).mul
      ((theta_den (t.2.ch ch)).1 z)).div (tw.1 z) ne, eq ▸ Germ.coe_eq.2 ?_⟩
    filter_upwards [eventually_residual_mem_meet hw.2, eventually_residual_mem_meet (t.2.ch ch), gen_mem tw.1 ne] with v a b _
    rw [mem_meet_iff_den_ne_zero] at a b
    simp only [den_append, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, mul_pow, pow_succ]; field_simp
  choose γ γ1 γ2 g g1 g2 using this
  refine ⟨fun a s => cob (fun t => if a.1 = t then γ a else 0) s.1, g, fun a => ⟨_, fun t _ => ?_, rfl⟩, g1, fun a s => ?_, fun s => ?_⟩
  · dsimp only; split_ifs with e; exacts [le_rat' (e ▸ γ1 a), AddSubgroup.zero_mem _]
  · rw [← cob_mul]; exact cob_mem fun t _ _ => by split_ifs; exacts [γ2 a, by simp]
  simp only [eqNear_iff, ← cob_mul, ← cob_sum]
  rw [cob_congr (c' := e) fun t le l => ?_]
  · exact e2 s s.2
  rw [Fintype.sum_eq_single ⟨t, s.2.face le l⟩ fun a ne => by rw [if_neg fun e => ne (Subtype.ext e), mul_zero], if_pos rfl, g2]

theorem exists_mul {A : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))} (fin : T.Finite) (h : ∀ s, IsListOfLengthIn T r s → c s ∈ rat (A s)) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ s, IsListOfLengthIn T r s → q • c s ∈ A s := by
  choose! q q0 hq using h
  refine ⟨∏ s ∈ (finite_in fin r).toFinset, q s, Finset.prod_ne_zero_iff.2 (by simpa), fun s h => ?_⟩
  obtain ⟨l, e⟩ := Finset.dvd_prod_of_mem q ((finite_in fin r).mem_toFinset.2 h)
  rw [e, mul_nsmul]; exact nsmul_mem (hq s h) _

variable (S r c) in
def NoPole (z : n × X.Φ → ℂ) : Prop :=
  ∃ e : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), (∀ t, e t ∈ mer t z) ∧ ∀ s, IsListOfLengthIn S r s → c s - cob e s ∈ near z

theorem Wide.noPole (o : Fin d ≃ n × X.Φ) (hT : Wide N x L T) (hw : Good X N w) (hr : r < d) (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ sec X N y (w ++ s))
    (z : Cyc T r c) (v) (hv : v ∈ meet gn w) : NoPole r T c v := by
  classical
  have gd {r s} (h : IsListOfLengthIn T r s) := hw.append (h.ch hT.ch)
  choose! f f1 f2 using fun s (h : IsListOfLengthIn T r s) => exists_rep (gd h).2 (hc s h)
  obtain ⟨L₁, ⟨hL, c₀, m⟩, ⟨u, -, -, ug, -⟩, hm, hf⟩ := (hw.ev.and <| (ev_family hT.fin hT.ch).and <|
    ((finite_in hT.fin (r - 1)).eventually_all.2 fun s h => (gd h).ev).and <|
    (finite_in hT.fin r).eventually_all.2 fun s h => ev_bundle (gd h) (f1 s h)).exists
  obtain ⟨χ, hχ⟩ := exists_chr hL.tors y
  obtain ⟨L', le, hl, rg⟩ : ∃ L' ≤ L₁, IsLat L' ∧ ∀ s ∈ {s | IsListOfLengthIn T r s}, IsReg L' (meet gn (w ++ s)) (f s) := by
    refine Set.Finite.induction_on_subset (motive := fun A _ => ∃ L' ≤ L₁, IsLat L' ∧ ∀ s ∈ A, IsReg L' (meet gn (w ++ s)) (f s)) _
      (finite_in hT.fin r) ⟨_, le_rfl, hL.lat, by simp⟩ fun {s _} h _ _ ⟨L', le, hl, rg⟩ => ?_
    obtain ⟨L'', le', e⟩ := (hf s h χ hχ).1.1
    have := hl.inf ((tors_eq hL.lat hl le).trans (tors_eq hL.lat e.choose_spec.1.lat le').symm)
    exact ⟨_, inf_le_left.trans le, this, Set.forall_mem_insert.2 ⟨e.mono this inf_le_right, fun s h => (rg s h).mono this inf_le_left⟩⟩
  have af (c : Chart X.ι L₁) : IsAff L' c.gen := ⟨_, c.pol.mono hl le, _, theta_anti le c.int.1, rfl⟩
  have := Module.Finite.iff_fg.2 (hT.lev.lat.fg.map L'.mkQ)
  have : Finite (L.map L'.mkQ) := Module.finite_of_fg_torsion _ <| by
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨m, m0, hm⟩ := ((tors_eq hL.lat hl le).trans hL.tors).ge (hT.lev.tors.le (mem_tors hz))
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (by simpa)⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero L' (x := (m : ℤ) • z)).2 (by rwa [natCast_zsmul]))⟩
  have ex := (af c₀).exactAt (fun i => af (u i)) (Set.finite_range fun q : L.map L'.mkQ => 𝐞 x + q.1.out).toFinset
    (fun z _ => (em' (z - 𝐞 x ∈ L)).imp (fun h => (hT.gen z h).elim fun U h => ⟨⟨U, h.1⟩, (ug _).ge h.2⟩) fun h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨_, _, h, rfl⟩, rfl⟩, by rw [← sub_sub]; exact (Submodule.Quotient.eq L').1 (Quotient.out_eq _).symm⟩)
    (r := r) (.inr (by rwa [← Fintype.card_congr o, Fintype.card_fin]))
  have ma (s : List T) : meet gn w ∩ meet (fun i => gn i.1) s = meet gn (w ++ s.map Subtype.val) := by
    rw [← meet_map (U := gn) Subtype.val]; exact Set.ext fun _ => List.forall_mem_append.symm
  simp only [m.gen, ug, ma] at ex
  obtain ⟨b, b1, b2⟩ := ex (fun s => f (s.map Subtype.val)) (fun s l => rg _ (in_map l)) fun s l v hv => by
    have h := in_map l
    rw [← cob_map]
    refine eq_of_coe ((cob_mem fun t le e => rep_mono (gd h).2 (by clear * - le; grind) (f1 t (h.face le e))).1 v hv) continuousAt_const ?_
    rw [coe_cob, cob_congr fun t le e => f2 t (h.face le e)]; exact z _ h
  obtain ⟨b, rfl⟩ := exists_map b
  suffices Bd T (fun t => (mer t v).toAddSubgroup) r c from this.imp fun e h => ⟨h.1, fun s hs => by simp [h.2 s hs]⟩
  refine .of (b := fun s => (b s : Fn (n × X.Φ))) (fun s l h => ?_) fun s h => ?_
  · obtain ⟨-, c, hc⟩ := hm s ⟨by omega, h⟩
    obtain ⟨l, θ, i, e⟩ := (Variety.isReg_iff (G := b s) (c.pol.mono hl le) (theta_anti le c.int.1)).1 (by
      obtain ⟨s, e, rfl⟩ := IsListOfLengthIn.lift ⟨rfl, h⟩
      exact IsReg.subset (b1 s (e ▸ l)) hc.gen.le)
    exact mem_mer_of_isMeromorphicWithPolesAlong ⟨l, _, (i.1 v).div (((theta_den hw.2).1 v).pow l) (pow_ne_zero l (mem_meet_iff_den_ne_zero.1 hv)),
      Germ.coe_eq.2 ((ok_of_isChart (hL.chart hc.ne)).ne.mono fun z h => by simp [e z h, hc.θ, den_append, mul_pow, div_div])⟩
  rw [← f2 s h, ← coe_cob]
  refine Germ.coe_eq.2 ((eventually_residual_mem_meet (gd h).2).mono fun z hz => ?_)
  obtain ⟨s, l, rfl⟩ := h.lift
  rw [cob_map]; exact sub_eq_zero.1 (b2 s l hz)

theorem Wide.bd_of (o : Fin d ≃ n × X.Φ) (hT : Wide N x L T) (hw : Good X N w) (hr : r ≤ d) (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ sec X N y (w ++ s))
    (key : ∀ z ∈ meet gn w, NoPole r T c z) : Bd T (fun s => sec X N y (w ++ s)) r c := by
  obtain _ | r := r
  · obtain ⟨G, m, e⟩ := exists_rep hw.2 (by simpa using hc [] : c [] ∈ sec X N y w)
    refine Bd.zero.congr fun s h => ?_
    rw [in_zero.1 h, ← e]
    exact .symm (Germ.coe_eq.2 ((eventually_residual_mem_meet hw.2).mono fun z hz => eq_of_ae (m.1 z hz) continuousAt_const
      (coe_mem_near.1 ((key z hz).elim fun _ h => by simpa [e] using h.2 []))))
  obtain ⟨b, b1, b2⟩ := bd_of_near hT.fin hT.ch hw hc fun v hv => (key v hv).imp fun e h => ⟨fun t _ => h.1 t, h.2⟩
  obtain ⟨q, q0, hq⟩ := exists_mul (r := r) hT.fin fun s _ => b1 s
  replace q0 := Nat.cast_ne_zero (R := ℂ).2 q0
  obtain ⟨e, e1, f, -, e2⟩ := hT.depth o hw hr q0 hq fun s h => ⟨_, hc s h, by rw [cob_smul, b2 s h, Nat.cast_smul_eq_nsmul]⟩
  refine .of (fun s l h => e1 s ⟨by omega, h⟩) fun s h => smul_right_injective _ q0 ?_
  have := cob_congr fun t le l => e2 t (h.face le l)
  rwa [cob_cob, cob_sub, cob_smul, cob_smul, ← b2 s h, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℂ] at this

theorem Wide.bd (o : Fin d ≃ n × X.Φ) (hT : Wide N 0 L T) (hw : Good X N w) (hr : r ≤ d) (hc : ∀ s, IsListOfLengthIn T r s → c s ∈ sec X N y (w ++ s))
    (z : Cyc T r c) (h : r = d → ∀ z ∈ L, z ∈ meet gn w → NoPole r T c z) : Bd T (fun s => sec X N y (w ++ s)) r c := by
  refine hT.bd_of o hw hr hc fun v hv => ?_
  obtain lt | rfl := hr.lt_or_eq
  · exact hT.noPole o hw lt hc z v hv
  by_cases m : v ∈ L
  · exact h rfl v m hv
  obtain ⟨U, hU, g⟩ := hT.gen v (by simpa)
  obtain ⟨e, e1, e2⟩ : Bd T (fun t => (mer t v).toAddSubgroup) r c := .of (fun t l ht => mem_meromorphic_of_mem_sections (fun V m => by
    simp only [List.mem_append, List.mem_cons] at m
    obtain m | rfl | m := m
    exacts [.inr ⟨hw.2 V m, hv V m⟩, .inr ⟨hT.ch V hU, g⟩, .inl m]) (hc (U :: t) (l ▸ IsListOfLengthIn.cons ⟨rfl, ht⟩ hU))) (z.cone hU)
  exact ⟨e, e1, fun s hs => by simp [e2 s hs]⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
