import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Regularity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.BlocksWithLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityInBlocks
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂.Site
open Filter Chars PurityLeadingForms PreBlocks
variable {p : ℕ} [Fact p.Prime] {C ι σ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [Fintype σ] {Z : Sys p C} {E : Site Z ι} {L : Subgroup (𝔾 p)} {N M : Subgroup Z.K.toSubgroup}
  {χ : 𝔾 p → Cˣ} {y : 𝔾 p → σ → ℤ_[p]}

theorem Fld.wit (f : E.Fld L) (h : E.Thru χ) (A : σ → (𝔾 p → Cˣ) → (Z.B.Pt → C) → Prop) (w : ∀ k, Gen.PolynomialWitness L L 1 (A k))
    (a : ∀ k, ∃ t, E.Slope L t ∧ A k χ (E.form L χ 1 t)) : ∃ ν, Z.Twist L E.T ν ∧ ∀ k, A k ν (Z.z L E.T ν) := by
  choose t s a using a
  have fac := f.fac h
  choose P ne hP using fun k => (w k).wit χ _ (h.twist.isChar.mono f.le) (fac.isForm (s k)) (a k)
  have e (k t) : ((P k).eval₂ MvPolynomial.C (E.lead L χ 1 ·.1)).eval t = (P k).eval (E.form L χ 1 t ·.1) := (MvPolynomial.eval_assoc ..).symm
  obtain ⟨y, arc, n⟩ := f.dense fun k => ⟨t k, s k, (e k _).trans_ne (ne k)⟩
  simp only [e] at n
  have lim := tendsto_pi_nhds.2 fun x : pts Z.B L => fac.lead arc x.2
  obtain ⟨ξ, t0, n⟩ := (Crys.Disc.t_ne.and (eventually_all.2 fun k => (((P k).continuous_eval.tendsto _).comp lim).eventually_ne (n k))).exists
  obtain ⟨u, u0, eig⟩ := exists_eig_all (Gen.twist_of_toral fac.twist (arc.toral ξ)).isChar (tame_same (Z := Z) (arc.toral ξ))
  exact ⟨χ * tw y ξ, by simpa using Gen.twist_mul_of_toral fac.twist (arc.toral ξ), fun k => (w k).smul _ _ _ _ (pow_ne_zero (ord L (1 : 𝔾 p → Cˣ) E.Q) t0)
    (fun x _ => by simp [t0]) (hP k _ ⟨fun _ => .id, fun _ _ _ => rfl, u ∘ Z.B.slot, fun _ => u0 _, fun l m r => by simp [Z.B.slot_smul, eig l m],
      Z.B.cols_mul u⟩ (fun x => (ξ.t ^ ord L (1 : 𝔾 p → Cˣ) E.Q)⁻¹ • Z.z L E.T (χ * 1 * tw y ξ) x) (n k))⟩

theorem Fld.gaussian (f : E.Fld L) (h : E.Thru χ) {T b s₀ t} (c : ∀ s ∈ T, ∃ t, E.Slope L t ∧ Z.B.Coupled L (E.form L χ 1 t) s s₀) (hb : b ∈ (T : Set Z.B.S))
    (ne : Z.place b ∉ (Z.place s₀).prime L) (s : E.Slope L t) : Z.B.Gaussian L χ T (E.form L χ 1 t) := by
  have := Gen.charZero p C
  have := Gen.fin f.ok
  obtain ⟨n, v, mem, -, su⟩ := Z.B.exists_slot_reps L T
  by_contra no
  obtain ⟨ν, t, k⟩ := f.wit h (fun k : Option (Fin n) => k.elim (fun χ f => ¬ Z.B.Gaussian L χ T f) fun i => Gen.Mixed L (v i) s₀)
    (Option.forall.2 ⟨Gen.polynomialWitness_not_gaussian, fun _ => Gen.polynomialWitness_mixed le_rfl⟩)
    (Option.forall.2 ⟨⟨t, s, no⟩, fun i => (c _ (mem i)).imp fun t k => ⟨k.1, Gen.mixed (by simpa using (f.fac h).isForm k.1) k.2⟩⟩)
  refine k none (Sys.gaussian t (fun s m => ?_) hb ne)
  obtain ⟨i, m⟩ := su s m
  rw [Coupled, orb_eq m]; exact Gen.Mixed.coupled (k (some i))

instance : MulAction Z.K.toSubgroup E.Q where
  smul g z := ⟨g.1 • z.1, smul_mem g.2 z.2⟩
  one_smul z := Subtype.ext (one_smul (𝔾 p) z.1)
  mul_smul g l z := Subtype.ext (mul_smul g.1 l.1 z.1)

instance : Finite (MulAction.orbitRel.Quotient Z.K.toSubgroup E.Q) := .of_surjective (fun i : ι => ⟦⟨_, q_mem i⟩⟧)
  (Quotient.ind fun ⟨_, i, g, m, e⟩ => ⟨i, .symm (Quotient.sound ⟨⟨g, m⟩, Subtype.ext e⟩)⟩)

theorem orb_val {z z' : E.Q} : z.1 ∈ orb (up M) z'.1 ↔ z ∈ orb M z' := by
  rw [orb_up]; exact exists_congr fun g => and_congr_right' (Subtype.ext_iff (a1 := g • z')).symm

theorem slope_of {t : E.Q → C} (h : Inv M t) : E.Slope (up M) t := fun _ _ m => h.eq (orb_val.1 m)

variable (E χ) in
def F (M : Subgroup Z.K.toSubgroup) (η : Z.K.toSubgroup → Cˣ) : (Z.B.X ⊕ E.Q → Z.B.V × C) → C := both (E.form (up M) χ (ex η))

theorem F_one : E.F χ M 1 = both (E.form (up M) χ 1) := by rw [F, ex_one]

variable (U : NonvanishingEigenfunction Z.B Z.K.toSubgroup χ)

theorem Fac.isForm' {η} (h : E.Fac (up M) χ (ex η)) (c : IsChar M η) : (U.ext E.Q).IsForm M η (E.F χ M η) :=
  U.isForm c (fun _ i => h.isForm (slope_of i)) (fun _ _ _ a b c e => h.congr a (slope_of b) (slope_of c) fun z s => e z fun g m k =>
    (ex_apply g).symm.trans (s g (mem_up.2 m) (congrArg Subtype.val k))) fun _ _ _ _ a b c e => h.affine a (slope_of b) (slope_of c) fun v n => orb_val.2 (e v n)

theorem Fld.tower (f : E.Fld (up N)) (gal : Galois (up N) Z.K) (h : E.Thru χ) (reg : Reg Z (up N) E.T χ) {x} (hx : Inv Z.K.toSubgroup x)
    (ne : E.form (up N) χ 1 0 x ≠ 0) : (U.ext E.Q).Tower N ⊤ 1 (E.F χ) := by
  have fac {M η} (le r) (c : CharOf N M η) := f.factor gal h (up_mono.2 le) (reach_up.2 r) (charOf_up c)
  have nz {M η} (le r) (c : CharOf N M η) := f.form_ne gal h reg hx ne (up_mono.2 le) (reach_up.2 r) (charOf_up c)
  refine ⟨⟨le_top, fun g _ x m => (normal_up gal).1 x m g⟩, reach_up.1 (Z.reach f.ok), fun M η le r c => ?_, fun M M' η le r c I _ θ l => ?_,
    fun M η le r c g _ k z hz => ?_, fun M η le r c => ⟨blk E.Q x, inv_blk (hx.mono up_le), by rw [F, both, fst_blk, snd_blk]; exact nz le r c⟩⟩
  · rw [one_mul]; exact (fac le r c).isForm' U c.1
  · simp only [F, ex_mul]
    exact (f.artin gal h reg (up_mono.2 le) (reach_up.2 r) (charOf_up c) (lists_up l)).imp fun _ e z i => e _ _ (slope_of (inv_snd i)) (inv_fst i)
  obtain ⟨a, e⟩ := (fac le r c).conj g.2 (all_up.2 fun m i => ⟨mem_up.2 (k m i).1, (ex_apply (g * m * g⁻¹)).trans ((k m i).2.trans (ex_apply m).symm)⟩)
  have := e 0 x (slope_of .zero) (hx.mono up_le)
  rw [hx.tr_eq g.2, Pi.zero_comp] at this
  obtain rfl := (mul_eq_right₀ (nz le r c)).1 this.symm
  exact (e _ _ (slope_of (inv_snd hz)) (inv_fst hz)).trans (one_mul _)

theorem Aux.blocks (a : E.Aux (up N) L) (h : E.Thru χ) (T : Set (Z.B.S ⊕ E.Q)) (sub : T ⊆ (Set.range .inr)ᶜ) (st : ∀ g : Z.K.toSubgroup, ∀ s ∈ T, g • s ∈ T)
    (c : ∀ s ∈ T, ∀ s' ∈ T, (U.ext E.Q).Coupled N (E.F χ N 1) s s') : (U.ext E.Q).Gaussian N 1 T (E.F χ N 1) := by
  rw [Set.compl_range_inr] at sub
  obtain ⟨T, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 sub
  obtain rfl | ⟨s, m⟩ := T.eq_empty_or_nonempty
  · refine fun x _ _ => ⟨0, fun n s φ e k => ?_⟩
    have : IsEmpty (Fin n) := ⟨fun i => (k i).1.elim fun _ => And.left⟩
    simp
  rw [F_one] at c ⊢
  obtain ⟨g, k, n⟩ := a.split _ (Z.place_mem s)
  exact U.gaussian s fun t i => a.toFld.gaussian (b := g • s) h (fun b j => (U.coupled (c _ ⟨b, j, rfl⟩ _ ⟨s, m, rfl⟩)).imp fun _ => And.imp_left slope_of)
    (Sum.inl_injective.mem_set_image.1 (st ⟨g, k⟩ _ ⟨s, m, rfl⟩)) (by rwa [Z.place_smul]) (slope_of i)

theorem Fld.near' (f : E.Fld (up M)) (h : E.Thru χ) (fl : E.Full y) {I : Type} (x : I → Z.B.X ⊕ E.Q → Z.B.V × C) (hx : ∀ i, Inv M (x i))
    (P : MvPolynomial I C) : P.eval (fun i => E.F χ M 1 (x i)) ≠ 0 →
    Near fun θ => ∃ Φ : Z.B.Deform (up M) (tw y θ), P.eval (fun i => E.F (χ * tw y θ) M 1 (move _ Φ (x i))) ≠ 0 := by
  simp only [F_one]
  exact f.near h fl _ _ (fun i => inv_fst (hx i)) fun i => slope_of (inv_snd (hx i))

theorem Fld.ev_coupled (f : E.Fld (up M)) (h : E.Thru χ) (fl : E.Full y) (θ₀) : ∀ᶠ θ in zariskiBallGenericFilter p C σ, ∀ s s',
    (U.pre E.Q).Coupled M (E.F (χ * tw y (θ₀ * θ)) M 1) s s' ↔ ∃ θ, (U.pre E.Q).Coupled M (E.F (χ * tw y θ) M 1) s s' := by
  have key (s s') : ∀ᶠ θ in zariskiBallGenericFilter p C σ, (∃ θ, (U.pre E.Q).Coupled M (E.F (χ * tw y θ) M 1) s s') →
      (U.pre E.Q).Coupled M (E.F (χ * tw y (θ₀ * θ)) M 1) s s' := eventually_imp_distrib_left.2 fun ⟨θ, x, u, v, a, b, c, d, e, n⟩ =>
    Near.ev' (A := fun χ => (U.pre E.Q).Coupled M (E.F χ M 1) s s') ((f.near' (h.mul (fl.toral θ)) fl ![x, x + u + v, x + u, x + v]
      (fun i => by fin_cases i; exacts [a, (a.add b).add c, a.add b, a.add c]) (.X 0 * .X 1 - .X 2 * .X 3) (by simpa [mix] using n)).mono fun _ ⟨Φ, n⟩ =>
        ⟨_, _, _, move_inv Φ a, move_inv Φ b, move_inv Φ c, U.move_on Φ d, U.move_on Φ e, by simpa [mix] using n⟩) θ₀
  have := fin_up.1 (Gen.fin f.ok)
  obtain ⟨n, v, -, -, su⟩ := (U.pre E.Q).exists_slot_reps M .univ
  refine (eventually_all.2 fun i => eventually_all.2 fun j => key (v i) (v j)).mono fun θ k s s' => ⟨fun c => ⟨_, c⟩, ?_⟩
  obtain ⟨i, a⟩ := su s trivial
  obtain ⟨j, b⟩ := su s' trivial
  unfold Coupled
  rw [orb_eq a, orb_eq b]; exact k i j

theorem Aux.toral {N} (a : E.Aux N L) (fl : E.Full y) {η} (c : CharOf N L η) : ∃ θ : Disc p C σ, ∀ g ∈ L, tw y θ g = η g := by
  have := Gen.charZero p C
  obtain ⟨u, n, hom, triv, mem⟩ := a.top
  have le : L ≤ Z.K := a.leω.trans Z.Kω_le
  let φ := ((ArtinSoluble.Aux.red p n).comp (Gen.toContinuousMonoidHom₂ (Gen.hmono hom le le_rfl))).toMonoidHom
  obtain ⟨μ, e⟩ : ∃ μ : φ.range →* Cˣ, ∀ g, μ (φ.rangeRestrict g) = η g :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨c.1.hom, fun g m =>
      c.2 _ ((mem _ g.2).2 (ArtinSoluble.Aux.toZModPow_eq_zero.1 (congrArg Subtype.val m)))⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
  obtain ⟨ξ, rfl⟩ := MonoidHom.restrict_surjective C φ.range μ
  exact (fl.full _ (PurityLeadingForms.toral ⟨hom, triv⟩ (.comp ⟨ξ, continuous_of_discreteTopology⟩ (ArtinSoluble.Aux.red p n)))).imp fun θ k g m => (k g (le m)).trans (e ⟨g, m⟩)

theorem Aux.same (a : E.Aux (up N) (up M)) (r : Reach Z.K.toSubgroup (up M)) (h : E.Thru χ) (fl : E.Full y) (θ₀) : ∀ᶠ θ in zariskiBallGenericFilter p C σ, ∀ η, CharOf N M η → ∀ s s',
    (U.pre E.Q).Coupled M (E.F (χ * tw y (θ₀ * θ)) M η) s s' ↔ (U.pre E.Q).Coupled M (E.F (χ * tw y (θ₀ * θ)) M 1) s s' := by
  have := Gen.fin a.ok
  obtain ⟨I, _, o, -, su⟩ := Gen.reps fun η : {η : 𝔾 p → Cˣ // CharOf (up N) (up M) η} => η.2
  choose μ e using fun i => a.toral fl (o i).2
  have ev := (a.toFld.mono a.le (Z.admissibleMono a.ok a.le r)).ev_coupled U h fl
  filter_upwards [ev θ₀, eventually_all.2 fun i => ev (θ₀ * μ i)] with θ k l η c s s'
  obtain ⟨i, eq⟩ := su ⟨_, charOf_up c⟩
  rw [k, ← l i, F_one, F, (a.toFld.factor a.galois (h.mul (fl.toral (θ₀ * θ))) a.le r (charOf_up c)).shift (fl.toral (μ i))
    fun g m => (e i g m).trans (eq g m), mul_assoc χ, ← tw_mul, mul_right_comm]

theorem Fld.near_not (f : E.Fld (up M)) (h : E.Thru χ) (fl : E.Full y) (n : ¬ (U.ext E.Q).Gaussian M 1 .univ (E.F χ M 1)) :
    Near fun θ => ∀ V : NonvanishingEigenfunction Z.B Z.K.toSubgroup (χ * tw y θ), ¬ (V.ext E.Q).Gaussian M 1 .univ (E.F (χ * tw y θ) M 1) := by
  have := Gen.charZero p C
  unfold Gaussian at n; push Not at n
  obtain ⟨x, hx, ne, n⟩ := n
  obtain ⟨_, d, P, hd, ne, z⟩ := (Fac.isForm' U (by rw [ex_one]; exact f.fac h) .one).exists_equation (B := U.ext E.Q) hx ne n
  exact (f.near' h fl _ (fun i => hx.add (dirs_le_pts (hd i))) P ne).mono fun θ ⟨Φ, n⟩ V g =>
    n (z (E.F (χ * tw y θ) M 1 ∘ move _ Φ) x fun n => (g _ (move_inv Φ hx) n).elim fun _ => U.deform Φ V)

end ArtinSoluble.L.Purity₂.Site
