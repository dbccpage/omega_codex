import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.BlockDiagonalRoots
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LogSumLowerBound
def Q (x : ℕ → ℝ) : ℝ := (-40153410429509305377921047737291733573887382782756264615797172993010035795203969723613711064629248000000) * x 1
    + (121479694173200382797284591934833367746527732460925695521573732560653773024974978431951188742897664000000) * x 2
    + (-152113353921425762212860657839884097245206380206547779631576207386828985330482330292116094385152000000000) * x 3
    + (106105093318128053163608250131019687377183664806274027088440755525111641930763733336129740007000000000000) * x 4
    + (-45179837586982802327349707009097890893951273212779332120664984925552223423894083503320341250000000000000) * x 5
    + (12327837170051934056355236635378866176540602582581203582509634428734225605500430997840348144531250000000) * x 6
    + (-2210636331461254090188945794529538268308280498519552241411115362241592671203475518884033203125000000000) * x 7
    + (262229485424606981810053088770281195754384073039178602877773793175064785710592106415212154388427734375) * x 8
    + (-20295588380728913417250565722399600060795817203171780295706758754924152503348812222480773925781250000) * x 9
    + (981656928497156582008046654602232368587290030914991398959140447035223815633909776806831359863281250) * x 10
    + (-26835448948420750554953488267144715550080947472928679260870590250647112755104899406433105468750000) * x 11
    + (315466515733092804041027317537171344247218240762076181424598217458015875308774411678314208984375) * x 12
theorem Q_ge (u : ℝ) (hu : 0 ≤ u) : 3224940156535146404000541349220895533949120832937649607426146213002752638383720490244610900518502400000 * (u - 5) ≤ Q fun k => ((u / 5) ^ 3) ^ k := by
  have : (Q fun k => ((u / 5) ^ 3) ^ k) - 3224940156535146404000541349220895533949120832937649607426146213002752638383720490244610900518502400000 * (u - 5) =
      ((u - 4) * (u - 6) * (u - 8) * (u - 10) * (u - 11) * (u - 13)) ^ 2 * (213903126315355947190896231094466096880055824070157834718357316517481201432126675662929920000 * u ^ 0
    + 303528037632804039283119069181249968474904389050602754976223814522183406461088843379507200000 * u ^ 1
    + 238900186331824880199410503941894895968517286876732550725852100687834620274479537033891020800 * u ^ 2
    + 133925257771562175143017021876247374802178737364205290979370575367515338950199975187678494720 * u ^ 3
    + 58832955331403252991083048928442353878168588497341585668592751599377653748919925321174286336 * u ^ 4
    + 21161556184575174416072031342304547876683415103553807936662885752802319954397186476824494080 * u ^ 5
    + 6393496417344192622529393732988977151803765905932283097409149171134700276507599353598939136 * u ^ 6
    + 1648512423305778041216736490387135695394772677762912510232859935923872260591263850143115264 * u ^ 7
    + 366834329514047311189935767552993960877261825279824755331655142664225349965121147402788608 * u ^ 8
    + 71004454607687051449807640804674394239974602660974290473002844961823419788742600868336640 * u ^ 9
    + 12023173468621582853379854492474688502714259619702964539860273254665284249869415765845120 * u ^ 10
    + 1787818443072673760221694403138683853847804181084085126551002534827370361689429828184960 * u ^ 11
    + 233988847620784332884117716323921045587975092933337497042309846962958561008207330891472 * u ^ 12
    + 26974866014916133667575909791749585929986210094634689320895665712312048913918128897472 * u ^ 13
    + 2737259196119294904738280713180011917915591264066943452495067461781666497927215091432 * u ^ 14
    + 243914569703811094147539222737303029226683965878228078872951626817083404344892265224 * u ^ 15
    + 19007048941965761812806428629517573149581406377332320738436118709935478028316702055 * u ^ 16
    + 1286771109579164564237581454051405165301493518192104679895665614545910962744798208 * u ^ 17
    + 74968106049525579654752227551881994782429052533173399311552626690186599423523686 * u ^ 18
    + 3706729646535631778634637772020940009139412429107082653044824127657651103642776 * u ^ 19
    + 152429358245346564576255230685341935564043062662985516946577716942359717150645 * u ^ 20
    + 5051455657430583958973954930214766718235346943532929125168933983027237896528 * u ^ 21
    + 128207795658997470187552432238031678770918507698312313031604159497842371574 * u ^ 22
    + 2254584164446353888993143887851757624649226378191491470288608824446331864 * u ^ 23
    + 21678693888907248932626383537036131006242561328764341060467392542753191 * u ^ 24) := by
    unfold Q; ring
  rw [← sub_nonneg, this]; positivity
theorem log_le (t : ℝ) (ht : 0 ≤ t) : 3224940156535146404000541349220895533949120832937649607426146213002752638383720490244610900518502400000 * (10 / 3) * Real.log t ≤ Q fun k => t ^ (2 * k) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [Q]
  have h := Q_ge (5 * Real.exp (2 / 3 * Real.log t)) (by positivity)
  have e : (5 * Real.exp (2 / 3 * Real.log t) / 5) ^ 3 = t ^ 2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num), ← Real.exp_nat_mul]
    conv_rhs => rw [← Real.exp_log ht, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [e, ← pow_mul] at h
  have := Real.add_one_le_exp (2 / 3 * Real.log t)
  linarith

theorem root_pow {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {n : ℕ} (hn : 1 ≤ n) (h : A ^ n = 1) :
    ∀ x ∈ A.charpoly.roots, x ^ n = 1 := by
  intro x hx
  have h1 : x ^ n ∈ (A ^ n).charpoly.roots := by rw [CharpolyRootsOfBlocks.roots_pow A n hn]; exact Multiset.mem_map_of_mem _ hx
  rw [h, charpoly_one] at h1
  have := Polynomial.isRoot_of_mem_roots h1
  simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at this
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)

theorem tr_pow {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (A ^ n).trace = (A.charpoly.roots.map (· ^ n)).sum := by
  rw [trace_eq_sum_roots_charpoly, CharpolyRootsOfBlocks.roots_pow A n hn]

theorem tr_inv {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (g : G) :
    (ρ g⁻¹).trace = (starRingEnd ℂ) (ρ g).trace := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card G = m + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  have h1 : g ^ (m + 1) = 1 := hm ▸ pow_card_eq_one'
  have h2 : g⁻¹ = g ^ (m + (m + 1)) := by rw [pow_add, h1, mul_one, inv_eq_iff_mul_eq_one, ← pow_succ', h1]
  rw [h2, map_pow, tr_pow _ (by omega), trace_eq_sum_roots_charpoly, map_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun x hx => ?_
  have h3 := root_pow (ρ g) (n := m + 1) (by omega) (by rw [← map_pow, h1, map_one]) x hx
  rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h3 (by omega)), pow_add, h3, mul_one]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h3])

theorem log_emb {K : Type} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x) : 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, Real.log ‖σ x‖ := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [← Real.log_prod (fun σ _ => by simpa using h0), ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 (Algebra.isIntegral_norm ℚ hx)
  rw [← hm]
  simpa using Real.log_intCast_nonneg m

theorem log_sum {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) : 0 ≤ ∑ g, Real.log ‖(ρ g).trace‖ := by
  set n := Nat.card G with hn
  have hp : 0 < n := Nat.card_pos
  have : NeZero n := ⟨hp.ne'⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hz := IsCyclotomicExtension.zeta_spec n ℚ K
  set ζ := IsCyclotomicExtension.zeta n ℚ K
  have h0 := Complex.isPrimitiveRoot_exp n hp.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / n)
  have ha : ∀ σ : K →ₐ[ℚ] ℂ, ∃ a, 1 ≤ a ∧ n.Coprime a ∧ σ ζ = ω ^ a := by
    intro σ
    obtain ⟨a, -, h1, h2⟩ := (h0.isPrimitiveRoot_iff).1 (hz.map_of_injective σ.injective)
    exact ⟨a + n, by omega, by simpa using h1.symm, by rw [pow_add, h0.pow_eq_one, mul_one]; exact h2.symm⟩
  choose a a1 a2 a3 using ha
  have hj : ∀ x : ℂ, ∃ j : ℕ, x ^ n = 1 → x = ω ^ j := by
    intro x
    by_cases hx : x ^ n = 1
    · obtain ⟨j, -, h⟩ := h0.eq_pow_of_pow_eq_one hx; exact ⟨j, fun _ => h.symm⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose j hj using hj
  have key : ∀ g, 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, Real.log ‖(ρ (g ^ a σ)).trace‖ := by
    intro g
    have := log_emb (K := K) ((ρ g).charpoly.roots.map fun x => ζ ^ j x).sum (IsIntegral.multiset_sum fun y hy => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (hz.isIntegral hp).pow _)
    convert this using 4 with σ
    rw [map_pow, tr_pow _ (a1 σ), map_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x hx => ?_
    have := hj x (root_pow (ρ g) hp (by rw [← map_pow, pow_card_eq_one', map_one]) x hx)
    simp only [Function.comp, map_pow, a3]
    rw [← pow_mul, mul_comm, pow_mul, ← this]
  have h2 := Finset.sum_nonneg (s := Finset.univ) fun g _ => key g
  rw [Finset.sum_comm] at h2
  have h3 : ∀ σ : K →ₐ[ℚ] ℂ, ∑ g, Real.log ‖(ρ (g ^ a σ)).trace‖ = ∑ g, Real.log ‖(ρ g).trace‖ := fun σ =>
    Equiv.sum_comp (powCoprime (a2 σ)) fun g => Real.log ‖(ρ g).trace‖
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h2
  have h4 : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  exact (mul_nonneg_iff_of_pos_left (by simpa using Module.finrank_pos)).1 h2

theorem core {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) :
    ¬ ∀ k ≤ 12, ∑ g, ‖(ρ g).trace‖ ^ (2 * k) = (Fintype.card G : ℝ) * k.factorial := by
  intro h
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun g _ => log_le _ (norm_nonneg (ρ g).trace)
  have h2 := log_sum ρ
  rw [← Finset.mul_sum] at h1
  simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  rw [h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num), h 12 (by norm_num)] at h1
  have h3 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  norm_num [Nat.factorial] at h1
  linarith
end PadicSections.G.FunctionFieldLanglands.LogSumLowerBound
theorem PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.noFin_holds : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.NoFin := fun _ _ _ _ ρ => PadicSections.G.FunctionFieldLanglands.LogSumLowerBound.core ((Units.coeHom _).comp ρ)
