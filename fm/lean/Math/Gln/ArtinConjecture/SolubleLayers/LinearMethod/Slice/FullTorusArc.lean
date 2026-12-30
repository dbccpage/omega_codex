import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FullFamilyAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Ratios
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.NormRelationExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.DominantTwists
noncomputable section
namespace ArtinSoluble.L.SliceTheory.Diag
open Function KuriharaNumbers
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' : Type} [CommRing O] [CommRing O'] {M : Meas X} {Q : Finset D.Probe} {U : KuriharaLevel D.K}

variable (U Q) in
structure Tor where
  G : Type
  [grp : CommGroup G]
  [top : TopologicalSpace G]
  [fin : IsFiniteZpModule p G]
  [free : IsMulTorsionFree G]
  E : Edge p G
  γ : Cl D.K.toSubgroup U.S →ₜ* G
  surj : Surjective γ
  ell : ∀ g, E.ℓ (γ g) = (Fam.edge D.B D.K U.S).ℓ g
  units : E.D = (Fam.edge D.B D.K U.S).D.map γ.toMonoidHom
  kills : ∀ q ∈ Q, γ (cl D.K U.S q.φ) = 1
  lift : ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [T1Space H] [IsMulTorsionFree H] (f : Cl D.K.toSubgroup U.S →ₜ* H),
    (∀ q ∈ Q, f (cl D.K U.S q.φ) = 1) → ∃ δ : G →ₜ* H, ∀ g, δ (γ g) = f g
attribute [instance] Tor.grp Tor.top Tor.fin Tor.free

theorem cl_phi_eq_toCl (S) (q : D.Probe) : cl D.K.toSubgroup S q.φ = toCl _ _ q.φK := dif_pos q.φK.2
theorem toT_phiK_eq_one (S : LagrangianBundles.Lev D) (q : D.Probe) : D.toT S.S q.φK = 1 :=
  q.toT_eq_one_of_mem_decomposition (fun m => q.not_good (S.good _ m q.isDeep.moving.not_mem_pPlaces).1) q.isDeep.isFrob.mem_D

variable (U Q) in
theorem nonempty_tor : Nonempty (Tor Q U) := by
  obtain ⟨G, _, _, _, _, γ, s, k, u⟩ := exists_torus (p := p) ((fun q : D.Probe => cl D.K.toSubgroup U.S q.φ) '' Q)
  simp only [Set.forall_mem_image] at k u
  have e (g) : (Fam.edge D.B D.K U.S).ℓ (toCl _ _ g) = .ofAdd (D.B.ell g) := Base.HasEll.ellOn_apply g
  obtain ⟨l, hl⟩ := u _ (Fam.edge D.B D.K U.S).ℓ fun q _ => by
    rw [cl_phi_eq_toCl, e, ← (⊥ : LagrangianBundles.Lev D).hasEll.ellOn_apply, toT_phiK_eq_one, map_one]
  have := (Fam.edge D.B D.K U.S).isClosed_D
  exact ⟨⟨G, .of l ((Fam.edge D.B D.K U.S).D.map γ.toMonoidHom) (.subgroup _ (this.isCompact.image γ.2).isClosed)
    ⟨_, ⟨_, Edge.γ_mem _, rfl⟩, (hl _).trans_ne (Edge.ℓ_γ _)⟩, γ, s, hl, rfl, k, u⟩⟩

namespace Tor
variable (Z : Tor Q U)
theorem hom : (Fam.edge D.B D.K U.S).IsHom Z.E Z.γ := ⟨fun d m => Z.units.ge ⟨d, m, rfl⟩, fun d _ => by rw [Z.ell]⟩

variable (X) in
abbrev tw : BoundaryTwist D.B D.K X.Λ (Z.E.𝔸 X.Λ) := ⟨U, Edge.map Z.hom (.id X.Λ)⟩

theorem ch (g) : (Z.tw X).ch g = Z.E.univ X.Λ (Z.γ (cl D.K U.S g)) := by simp [BoundaryTwist.ch, BoundaryTwist.iwasawaTwist]
theorem thru {q} (m : q ∈ Q) : (Z.tw X).ch q.φ = 1 := by rw [ch, Z.kills q m, map_one]; rfl
theorem coef (a) : (Z.tw X).coef a = algebraMap _ _ a := by simp [BoundaryTwist.coef, BoundaryTwist.iwasawaTwist, IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ Z.G) (Z.E.𝔸 X.Λ)]

theorem factor {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [IsMulTorsionFree H] {E : Edge p H} {f}
    (h : (Fam.edge D.B D.K U.S).IsHom E f) (k : ∀ q ∈ Q, f (cl D.K U.S q.φ) = 1) :
    ∃ j : Z.E.𝔸 X.Λ →+* E.𝔸 X.Λ, j.comp (algebraMap X.Λ _) = algebraMap _ _ ∧ ∀ a, j ((Z.tw X).f a) = Edge.map h (.id X.Λ) a := by
  obtain ⟨δ, e⟩ := Z.lift H f k
  have d : Z.E.IsHom E δ := by
    constructor <;> rw [Z.units] <;> rintro _ ⟨g, m, rfl : Z.γ g = _⟩ <;> rw [e]
    exacts [h.mem g m, Z.ell g ▸ h.ker g m]
  exact ⟨Edge.map d (.id _), RingHom.ext fun a => by simp [IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ Z.G) (Z.E.𝔸 X.Λ),
    IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ H) (E.𝔸 X.Λ)], Lead.map_map Z.hom d h e⟩

variable (X) in
theorem anti {S : LagrangianBundles.Lev D} (h : S.S ⊆ U.S) :
    ∃ j : Z.E.𝔸 X.Λ →+* _, j.comp (algebraMap X.Λ _) = algebraMap _ _ ∧ ∀ a, j ((Z.tw X).f a) = proj X h a :=
  Z.factor (isHom_proj h) fun q _ => by rw [ContinuousMonoidHom.comp_toFun, System.map_cl, cl_phi_eq_toCl]; exact toT_phiK_eq_one _ q

theorem exists_arc {z : Marked p} (mem : z.w ∈ U.S) (free : IsFreeFamily p fun i => Z.γ (cl D.K U.S (cond i z.τ z.φ))) {x : BoundaryTwist D.B D.K X.Λ O} (le : x.T ≤ U)
    (j : _ →+* O) (hj : ∀ a, j ((Z.tw X).f a) = x.f (lower le a)) (b : O) : ∃ f, x.IsArc ((Z.tw X).map f) (fun _ : Unit => z) 1 fun _ => b := by
  obtain ⟨f, f1, f2, f3⟩ : ∃ f : Z.E.𝔸 X.Λ →+* PowerSeries O, (∀ r, (f r).constantCoeff = j r) ∧ (∀ a, f ((Z.tw X).coef a) = .C (j ((Z.tw X).coef a))) ∧
      ∀ i, f ((Z.tw X).ch (cond i z.τ z.φ)) = .C (j ((Z.tw X).ch (cond i z.τ z.φ))) * (1 + .C (cond i 1 (-b)) * .X) := by
    simp only [ch, coef]
    exact Lead.exists_deformation free j _ fun i => (by simp : PowerSeries.constantCoeff (PowerSeries.C (cond i 1 (-b)) * .X) = 0)
  have e (r) : j ((Z.tw X).iwasawaTwist r) = x.iwasawaTwist (System.lower D.K.toSubgroup X.Λ (BoundaryExpansions.sub le) r) := (hj _).trans (congrArg x.f (BoundaryExpansions.lower_alg le r))
  have i (r) : ((Z.tw X).map f).iwasawaTwist r = f ((Z.tw X).iwasawaTwist r) := rfl
  simp only [BoundaryTwist.coef, BoundaryTwist.ch, RingHom.comp_apply, e, Bool.forall_bool, cond] at f2 f3
  exact ⟨f, le, fun _ => mem, fun r => (f1 _).trans (hj r), by simp only [i, f1, e, implies_true], by simp [i, f2], by simp [i, f3], by simp [i, f3]⟩
end Tor

theorem proj_lower {S : LagrangianBundles.Lev D} {T : KuriharaLevel D.K} (h : S.S ⊆ U.S) (le : U ≤ T) (a) : proj X h (lower le a) = proj X (h.trans (BoundaryExpansions.sub le)) a :=
  Lead.map_map (Fam.isHom_map D.B (le_refl D.K) (BoundaryExpansions.sub le)) (isHom_proj h) (isHom_proj (h.trans (BoundaryExpansions.sub le))) ((toCl_surjective _ _).forall.2 fun g => by
    simp only [← show cl D.K.toSubgroup T.S g = toCl _ _ g from dif_pos g.2, ContinuousMonoidHom.comp_toFun, System.map_cl]) a

abbrev marks (Q : Finset D.Probe) (q : Q) : Marked p := q.1.toMarked

variable (M Q) in
structure Good (x : BoundaryTwist D.B D.K X.Λ O) : Prop where
  thr : ∀ t b, (M.sys t b .K).Through x (marks Q)
  reg : ∀ t b, IsUnit ((M.sys t b .K).val x)
  diag : ∀ q, IsUnit (∑ b, (M.sys true b .K).poly x (marks Q) {q}) ∧
    IsUnit (∑ b, (M.sys true b .K).poly x (marks Q) {q} - ∑ b, (M.sys false b .K).poly x (marks Q) {q})

theorem Good.generise {f : Rg D.B X.Λ U →+* O} {f' : Rg D.B X.Λ U →+* O'} (h : Good M Q ⟨U, f⟩) (u : ∀ a, IsUnit (f a) → IsUnit (f' a))
    (root : ∀ t b (q : Q), BoundaryTwist.iwasawaTwist ⟨U, f'⟩ ((M.sys t b .K).base.euler U.S q.1.w q.1.φ) = 0) : Good M Q ⟨U, f'⟩ := by
  obtain ⟨A, _, g, j, j', _, rfl, rfl, z⟩ := exists_common f f' u
  have t (t b) : (M.sys t b .K).Through ⟨U, g⟩ (marks Q) :=
    ⟨(h.thr t b).norm, (h.thr t b).base.of_isUnit (fun _ => .of_map j _) fun q => z _ ((h.thr t b).base.root q) (root t b q)⟩
  have r (t b) : IsUnit ((M.sys t b .K).val ⟨U, g⟩) := .of_map j _ (h.reg t b)
  refine ⟨fun _ _ => (t ..).map j', fun _ _ => (r ..).map j', fun q => ?_⟩
  have := h.diag q
  simp only [Ratio.map (t _ _) (r _ _), ← map_sum, ← map_sub, isUnit_map_iff j] at this ⊢
  exact this.imp (.map j') (.map j')

theorem exists_marked_line_omega_eq_neg_one (T : SliceModulus D) : ∃ z : Marked p, IsPairs T (fun _ : Unit => z) ∧ (G.Line D.toR z.w ∧ z.w.tame z.τ = 1) ∧ D.ω z.φ = -1 := by
  obtain ⟨v, x, l, g, n, u, fr, x1, -⟩ := G.Fld.exists_line (D := D.toR) (.inr rfl) (one_mem D.K1) (map_one _) D.K T.lv.level.finite
  obtain ⟨τ, m, e⟩ := Place.tame_surjOn g.1 1
  refine ⟨⟨v, τ, _⟩, ⟨fun _ => ⟨⟨l.deep.1, ⟨⟨m, u m⟩, fun _ _ => e.dvd.trans (one_dvd _)⟩, fr⟩, l.deep⟩, fun _ => g, fun _ m => n v m rfl, ?_⟩,
    ⟨l, e⟩, by simp [(D.mem_Kω.1 (D.K1_le_Kω x1)).2]⟩
  rintro (i | i) (j | j) m
  exacts [rfl, (g.c_notMem_prime m).elim, (g.c_notMem_prime (System.mem_prime_iff.2 (System.mem_prime_iff.1 m).symm)).elim, rfl]

theorem exists_level (hM : M.Laws) [IsLocalRing O] {x : Pt X O} {z : Marked p} (h : (M.sys true false .K).Through x.tw (Sum.elim (marks Q) fun _ : Unit => z)) :
    letI T := BoundaryExpansions.add x.T.lv fun _ : Unit => z
    ∃ U, T ≤ U ∧ (∀ w ∈ U.S \ T.S, D.Good w) ∧ (∀ t b, IsUnit ((M.sys t b .K).eul x.tw (U.S \ T.S))) ∧
      ∀ Z : Tor Q U, IsFreeFamily p fun i => Z.γ (cl D.K U.S (cond i z.τ z.φ)) := by
  set T := BoundaryExpansions.add x.T.lv fun _ : Unit => z
  obtain ⟨V, hV, -, new, free⟩ := (hM.rich_unit_eulerFactors x).exists_free h.base.odd h.base.complex (BoundaryExpansions.add T (marks Q)).level
  obtain ⟨U, hU⟩ : ∃ U : KuriharaLevel D.K, U.S = T.S ∪ V \ (BoundaryExpansions.add T (marks Q)).S := ⟨⟨_, T.level.union (BoundaryExpansions.ps ⟨V, hV⟩ _)⟩, rfl⟩
  have new (w) (m : w ∈ U.S \ T.S) := new w ((hU.le m.1).resolve_left m.2)
  refine ⟨U, Set.subset_union_left.trans hU.ge, fun w m => ?_, fun t b => System.isUnit_eul _ _ fun w m φ fr => ?_, fun Z i => ?_⟩
  · obtain ⟨q, -, -, ⟨g, hg, rfl⟩, k, -⟩ := new w m
    exact (D.good_smul (D.K_le_F hg)).2 k
  · obtain ⟨q, -, -, pr, k, u⟩ := new w m
    have u := u t b
    have ps := Place.isPrimeSet_prime D.K.toSubgroup
    rw [Sys.eul, System.eul_union _ (ps _) (ps _) (System.disjoint_prime (ps _).stable k.c_notMem_prime), map_mul, ← Place.prime_eq_of_mem pr,
      ((hM.normRel t b .K fun _ => rfl).mono (T := x.T.lv) (Set.union_subset x.T.lv.level.2 x.T.R_subset)).base.eul_prime (fun k => m.2 (.inl k)) fr] at u
    exact isUnit_of_mul_isUnit_left u
  obtain ⟨π, one, rest⟩ := free _ h.base.deep (Sum.forall.2 ⟨BoundaryExpansions.mem_add, fun i => .inl (BoundaryExpansions.mem_add (Q := fun _ => z) i)⟩) h.base.inj (cond i (.inl (.inr ())) (.inr (.inr ())))
  have c {g} (m : g ∈ D.K.toSubgroup) : π.comp (toCl _ _) ⟨g, m⟩ = π (cl _ _ g) := by rw [cl, dif_pos m]; rfl
  obtain ⟨F, hF⟩ := ArtinSoluble.Aux.exists_cl (S := U.S) (π.comp (toCl _ _)) fun w n g m => by
    by_cases v : w ∈ V
    · obtain ⟨q, pr⟩ := Set.mem_iUnion.1 ((by_contra fun k => n (hU.ge (.inr ⟨v, k⟩)) : w ∈ (BoundaryExpansions.add T (marks Q)).S).resolve_left fun k => n (hU.ge (.inl k)))
      exact Lead.kills_inertia _ q.1.isDeep ((c _).trans (rest (.inl (.inl q)) (by cases i <;> simp))) pr g m
    · exact (congrArg π (toCl_inertia v m)).trans (map_one π)
  simp only [c] at hF
  obtain ⟨δ, e⟩ := Z.lift _ F fun q m => (hF _ q.φK.2).trans (rest (.inr (.inl ⟨q, m⟩)) (by cases i <;> simp))
  have d : z.IsDeep D.K := h.base.deep (.inr ())
  refine ⟨δ, ?_⟩
  cases i <;> simp only [e, Bool.forall_bool, cond, hF _ d.isFrob.1, hF _ d.isTau.1.2]
  exacts [⟨one, nofun, fun _ => rest (.inl (.inr ())) (by simp)⟩, ⟨one, fun _ => rest (.inr (.inr ())) (by simp), nofun⟩]

theorem good_of_tends {K : Type} [Field K] {F : BoundaryTwist D.B D.K X.Λ (PowerSeries K)} {A : Bool → Bool → Finset Q → K}
    (h : ∀ t b, Ratio.Tends (M.sys t b .K) (marks Q) F (A t b)) (d : ∀ q, ∑ b, A true b {q} ≠ 0 ∧ ∑ b, A true b {q} - ∑ b, A false b {q} ≠ 0) :
    Good M Q (F.map (algebraMap _ (FractionRing (PowerSeries K)))) := by
  choose t r s s1 s2 using h
  have u {a} (n : a ≠ 0) : IsUnit (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) a) := by simpa
  refine ⟨fun _ _ => (t ..).map _, fun _ _ => u (r _ _), fun q => ?_⟩
  simp only [fun a b => Ratio.map_eq (t a b) _ (u (r a b)) (s1 a b {q}), ← map_sum, ← map_sub]
  refine (d q).imp ?_ ?_ <;> exact fun n => u fun e => n (by simpa only [map_sub, map_sum, s2, map_zero] using congrArg PowerSeries.constantCoeff e)

theorem distinct (s : (⊤ : D.Layer).Splits Q) {T : SliceModulus D} {z : Unit → Marked p} (h : IsPairs T z) : G.Distinct D.K fun i => (lines Q z i).w := by
  have n (q : D.Probe) (i) : q.w ∉ (pairs D z i).w.prime D.K := fun ⟨g, m, e⟩ => q.not_good (e ▸ (D.good_smul (D.K_le_F m)).2
    (i.rec h.good fun i => (D.good_smul (D.basicData_Kc_le_F D.conjugation_mem_conjugationFixedField)).2 (h.good i)))
  rintro (i | i) (j | j) m
  exacts [congrArg _ (Subtype.ext (s.distinct _ i.2 _ j.2 m)), (n i j (System.mem_prime_iff.2 (System.mem_prime_iff.1 m).symm)).elim,
    (n j i m).elim, congrArg _ (h.distinct i j m)]

theorem half (z : Unit → Marked p) : lines Q z ∘ Embedding.sumMap (.refl Q) .inl = Sum.elim (marks Q) z := funext fun i => by cases i <;> rfl

theorem isUnit_euler_add_marked (hM : M.Laws) {x : Pt X O} {z : Marked p} (h : x.Passes z) (ω : D.ω z.φ = -1) {t} (n : (M.sys t true .K).NormRel x.T.lv.S) :
    IsUnit ((M.sys t true .K).eul x.tw ((BoundaryExpansions.add x.T.lv fun _ : Unit => z).S \ x.T.lv.S)) := by
  have fr := h.deep.isFrob
  rw [← BoundaryExpansions.add_S, Set.union_diff_cancel_left (BoundaryExpansions.disj fun _ => h.notMem).le_bot, Set.iUnion_const, Sys.eul, n.base.eul_prime h.notMem fr, System.apply_euler]
  have : (M.sys t true .K).base.H z.w = _ := (D.eulerPoly_congr (ψ := ⟨_, fr.1⟩) h.deep.moving.not_mem_pPlaces (D.isFrob_someFrob ..) fr _ _).trans
    (D.eulerPoly_deep (h.deep.deep.2 ⟨fr.mem_D, fr.1⟩) _ _)
  rw [this, hM.H_K, Polynomial.eval_map, Polynomial.eval₂_comp]
  simpa [R.Setting.branch, ω, BoundaryTwist.ch, BoundaryTwist.coef] using h.neg

theorem exists_good_arc (Z : Tor Q U) {K : Type} [Field K] [Infinite K] {x : BoundaryTwist D.B D.K X.Λ K} {z : Unit → Marked p} (n : ∀ q, (marks Q q).w ∉ U.S)
    (one : ∀ q ∈ Q, x.ch q.φ = 1) (arc : ∀ b, ∃ f, x.IsArc ((Z.tw X).map f) z 1 fun _ => b) (reg : ∀ t b, IsUnit ((M.sys t b .K).val x))
    (t0 : ∀ t, (M.sys t false .K).Through x (lines Q z)) (t1 : ∀ t, (M.sys t true .K).Through x (marks Q))
    (u0 : ∀ t, IsUnit ((M.sys t false .K).eul x (U.S \ (BoundaryExpansions.add x.T z).S))) (u1 : ∀ t, IsUnit ((M.sys t true .K).eul x (U.S \ x.T.S)))
    (full : G.Full (Sum.map id Sum.swap) (G.rk D.toR D.K) fun k => (M.sys k.1 false .K).poly x (lines Q z) k.2) :
    ∃ f : _ →+* FractionRing (PowerSeries K), Good M Q ((Z.tw X).map f) ∧ ∀ a, x.coef a = 0 → f (algebraMap _ _ a) = 0 := by
  let P (t) := (M.sys t false .K).poly x (lines Q z)
  have P0 (t) : P t ∅ = 1 := (Ratio.eq_iff (reg t _)).2 (by rw [(t0 t).kuriharaNumber_empty, mul_one])
  have rk : 2 ≤ G.rk D.toR D.K := (Fact.out : p.Prime).two_le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero))
  obtain ⟨b, den, hb⟩ := exists_slope (fun t => P t {.inr (.inl ())}) (fun t q => P t {.inl q, .inr (.inl ())}) (fun t q => P t {.inl q})
    (fun t q => (M.sys t true .K).poly x (marks Q) {q}) fun q => (cross_ne rk full q (.inl ()) :)
  obtain ⟨f, k⟩ := arc b
  have e (q : Q) : ((Z.tw X).map f).ch (marks Q q).φ = .C (x.ch (marks Q q).φ) := (congrArg f (Z.thru q.2)).trans (by rw [one _ q.2, map_one, map_one])
  have mv (t) := Ratio.moves k n e (reg t false) (half z ▸ (t0 t).comp _) (u0 t)
    (A := fun J => P t (J.map .inl ∪ {.inr (.inl ())}) + P t (J.map .inl) * b) (fun J => by
      have (I : Finset (Q ⊕ Unit)) : (M.sys t false .K).poly x (Sum.elim (marks Q) z) I = P t (I.map (.sumMap (.refl _) .inl)) := by rw [← half, Sys.poly, (t0 t).kuriharaNumber_comp]; rfl
      simp only [this]
      rw [Expansion.form, Fintype.sum_eq_add {()} ∅ (by decide) fun c h => absurd h (by revert c; decide)]
      refine congrArg₂ _ ((congrArg₂ _ (congrArg (P t) ?_) ?_).trans (mul_one _)) (congrArg₂ _ (congrArg (P t) ?_) ?_)
      · ext (i | i | i) <;> simp [-Subtype.exists]
      · simp [Expansion.mono_eq_prod]
      · ext (i | i | i) <;> simp [-Subtype.exists]
      · simp [Expansion.mono_eq_prod]) (by simpa [P0] using den t)
  refine ⟨(algebraMap _ _).comp f, good_of_tends (F := (Z.tw X).map f) (A := fun t c => cond c ((M.sys t true .K).poly x (marks Q))
    fun J => (P t {.inr (.inl ())} + b)⁻¹ * (P t (J.map .inl ∪ {.inr (.inl ())}) + P t (J.map .inl) * b)) (fun t => Bool.forall_bool.2 ⟨?_, ?_⟩) ?_, fun a z => ?_⟩
  · simpa only [Finset.map_empty, Finset.empty_union, P0, one_mul, Ring.inverse_eq_inv, cond] using mv t
  · exact Ratio.stays k n e (reg t true) (t1 t) (u1 t)
  · simpa only [Fintype.sum_bool, cond, Finset.map_singleton, ← Finset.insert_eq, Embedding.inl_apply] using hb
  · rw [RingHom.comp_apply, ← Z.coef, show f ((Z.tw X).coef a) = .C (x.coef a) from k.arc.alg a, z, map_zero, map_zero]

theorem exists_good (hM : M.Laws) (am : M.Ample) (s : (⊤ : D.Layer).Splits Q) (T : SliceModulus D) : ∃ (T' : SliceModulus D) (U : KuriharaLevel D.K) (Z : Tor Q U), T.lv ≤ U ∧ U ≤ T'.lv ∧
    ∀ (O : Type) [CommRing O] (j : _ →+* O), (∀ a ∉ X.𝔓.map (algebraMap X.Λ (Z.E.𝔸 X.Λ)), IsUnit (j a)) → Good M Q ((Z.tw X).map j) := by
  obtain ⟨z, pr, line, ω⟩ := exists_marked_line_omega_eq_neg_one T
  obtain ⟨y, le, anti, reg, pass, -, full⟩ := am T Q Unit _ s pr fun _ => line
  have pq (q : Q) := hM.passes_toMarked_of_ch_eq_one y.near (anti.thru Q q q.2)
  have t0 := hM.through_K (x := y.x) (b := false) (z := lines Q fun _ : Unit => z) (Sum.forall.2 ⟨pq, pass⟩) (distinct s pr) nofun
  have t1 (b) := hM.through_K (x := y.x) (b := b) (z := marks Q) pq (fun i j m => Subtype.ext (s.distinct _ i.2 _ j.2 m))
    fun _ q => (D.mem_Kω.1 (D.K1_le_Kω q.1.φ_mem_K1)).2
  obtain ⟨U, l, good, unit, free⟩ := exists_level (x := y.x) (Q := Q) (z := z) hM (by rw [← half]; exact (t0 true).comp _)
  have yU := BoundaryExpansions.le_add.trans l
  obtain ⟨T', UT⟩ : ∃ T' : SliceModulus D, U ≤ T'.lv := by
    have P := isPrimeSet_primesOf D.Kc.toSubgroup U.level.finite
    have sub : U.S ⊆ primesOf D.Kc U.S := fun w m => ⟨w, m, 1, one_mem _, one_smul _ _⟩
    refine ⟨⟨⟨_, P.mono D.setting_le_conjugationFixedField, U.level.2.trans sub⟩, fun _ m => sub (yU (y.x.T.R_subset m)), P.stable _ D.conjugation_mem_conjugationFixedField, ?_⟩, sub⟩
    rintro _ ⟨w, m, g, hg, rfl⟩ np
    refine (D.good_smul (D.basicData_Kc_le_F hg)).2 (by_contra fun n => n (good w ⟨m, fun k => n (k.elim (y.x.T.good w · (by simpa using np)) fun k => ?_)⟩))
    obtain ⟨_, g, hg, rfl⟩ := Set.mem_iUnion.1 k
    exact (D.good_smul (D.K_le_F hg)).2 (pr.good ())
  obtain ⟨Z⟩ := nonempty_tor Q U
  obtain ⟨j, hj⟩ : ∃ j : _ →+* y.V.κ, ∀ a, j ((Z.tw X).f a) = y.V.red (y.x.f (lower yU a)) := by
    obtain ⟨S, h, i, e⟩ := anti
    obtain ⟨j, -, k⟩ := Z.anti X (h.trans (BoundaryExpansions.sub yU))
    exact ⟨y.V.red.comp (i.comp j), fun a => by rw [e, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, k, proj_lower]⟩
  obtain ⟨f, gd, ker⟩ := exists_good_arc (M := M) Z (x := y.x.tw.map y.V.red) (fun q m => q.1.not_good (T'.good _ (UT m) q.1.isDeep.moving.not_mem_pPlaces))
    (fun q m => (congrArg y.V.red (anti.thru Q q m)).trans (map_one _))
    (Z.exists_arc (l (BoundaryExpansions.mem_add (Q := fun _ => z) ())) (free Z) (x := y.x.tw.map y.V.red) yU j hj) (fun t b => (reg t b).map y.V.red) (fun t => (t0 t).map _) (fun t => (t1 _ t).map _)
    (fun t => (unit t _).map y.V.red) (fun t => IsUnit.map y.V.red (x := (M.sys t true .K).eul y.x.tw (U.S \ y.x.T.lv.S)) (by
      rw [BoundaryExpansions.eul_tower BoundaryExpansions.le_add l]; exact (unit t _).mul (isUnit_euler_add_marked hM (z := z) (pass (.inl ())) ω (t1 _ t).norm)))
    (by simpa only [Ratio.map (t0 _) (reg _ _)] using full)
  refine ⟨T', U, Z, le_trans le yU, UT, fun O _ j u => gd.generise (fun a v => u _ fun m => v.ne_zero ?_) fun t b q => ?_⟩
  · exact (Ideal.map_le_iff_le_comap (K := RingHom.ker f)).2 (fun a m => ker a ((y.axis a).2 m)) m
  · have r := (t1 b t).base.root q
    suffices (Z.tw X).iwasawaTwist ((M.sys t b .K).base.euler U.S q.1.w q.1.φ) = 0 from (congrArg j this).trans j.map_zero
    rw [System.apply_euler, ← BoundaryTwist.ch, ← BoundaryTwist.coef] at r ⊢
    rw [anti.thru Q q q.2, Polynomial.eval_one_map, map_eq_zero_iff _ y.injective] at r
    rw [Z.thru q.2, Polynomial.eval_one_map, r, map_zero]

end ArtinSoluble.L.SliceTheory.Diag
