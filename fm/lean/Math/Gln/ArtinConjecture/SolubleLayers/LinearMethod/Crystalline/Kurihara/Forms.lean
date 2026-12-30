import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.LeadingTermRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Theta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Hartogs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ErrorTerm
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys
open Lines Kur Chars
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p}

theorem Kur.lead_val {G G' Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
    [IsMulTorsionFree G] [IsMulTorsionFree G']
    [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] {E : Edge p G} {E' : Edge p G'} {φ}
    (h : E'.IsHom E φ) (f : Λ' →+* Λ) [IsLocalHom f] {ι : Λ →+* A} (pt : IsPoint ι) (l : G' →ₜ* Multiplicative ℤ_[p]) {x y : n → G'}
    (hx : ∀ i, φ (x i) = 1) (hy : ∀ i, φ (y i) = 1) {c : Finset n → E'.𝔸 Λ'} (hc : ∀ J, (c J).IsOver) {e : Finset n → Iwasawa Λ G}
    (he : ∀ J (χ : Chars G C), ev ι (e J) χ =
      algebraMap C A (algebraMap ℚ_[p] C (Expansion.mono (fun i => (l (x i)).toAdd) (fun i => -(l (y i)).toAdd) J : ℤ_[p]))) :
    ∀ᶠ χ in E.near C, Lead (fun ξ : Disc p C => E'.val (ι.comp f) (∑ J, c J * algebraMap _ _
      (Expansion.mono (fun i => Iwasawa.of Λ' (x i) - 1) (fun i => 1 - Iwasawa.of Λ' (y i)) J)) (χ.comp φ * ξ.comp l)) (Fintype.card n)
      (E.val ι (∑ J, e J • Edge.map h f (c J)) χ) := by
  simp only [mul_comm (c _), ← Algebra.smul_def]
  set m := Expansion.mono (fun i => Iwasawa.of Λ' (x i) - 1) fun i => 1 - Iwasawa.of Λ' (y i)
  have pt' := pt.comp f
  have ov (J) := Edge.isOver_map f h (hc J)
  have aff := (Disc.affinoid (C := C)).comp l
  obtain ⟨r, -, lt, sub⟩ := aff.subset_ball (p := p)
  filter_upwards [E.val_sum pt .univ fun J _ => isOver_smul (e J) (ov J),
    eventually_all.2 fun J => (val_smul (C := C) pt (e J) (ov J)).and (Edge.val_map E' pt h f (hc J)),
    (h.tendsto C).eventually (eventually_all.2 fun J => (E'.overFun_val (C := C) pt' (hc J)).1.approx aff),
    (h.tendsto C).eventually (E'.eventually_mul_ball ((E'.val_sum (C := C) pt' .univ fun J _ => isOver_smul (m J) (hc J)).and
      (eventually_all.2 fun J => val_smul pt' (m J) (hc J))) lt)] with χ a b ap d
  have lm (J) : Lead (fun ξ : Disc p C => ev (ι.comp f) (m J) (χ.comp φ * ξ.comp l)) (Fintype.card n) (ev ι (e J) χ) := by
    convert! ((Lead.prod J fun i _ => Lead.apply (C := C) (l (x i))).mul
      (Lead.prod Jᶜ fun i _ => (Lead.apply (l (y i))).map (-.id C C))).map (algebraMapCLM C A) using 1
    · funext ξ
      have (g : G') : pt'.evHom (χ.comp φ * ξ.comp l) (.of Λ' g) = _ := ev_of _ g (χ.comp φ * ξ.comp l)
      show pt'.evHom (χ.comp φ * ξ.comp l) _ = _
      simp only [m, Expansion.mono, map_mul, map_prod, map_sub, map_one, this]
      simp [hx, hy, neg_add_eq_sub]
    · simp
    · rw [he, ← PadicInt.algebraMap_apply]; simp only [Expansion.mono, map_mul, map_prod]; simp
  simp only [a, b]
  refine (zero_add (Fintype.card n) ▸ Lead.sum .univ fun J _ => (lm J).mul (m := 0)
    (F' := fun ξ => E'.val (ι.comp f) (c J) (χ.comp φ * ξ.comp l)) (b := E'.val (ι.comp f) (c J) (χ.comp φ)) ?_).congr fun ξ k => ?_
  · convert! Lead.of_approx ((ap J).affine Disc.affinoid 1 l fun ξ k => ⟨ξ, k, by ext; simp⟩) using 3 <;> ext <;> simp
  · simp only [d _ (ball_anti (Set.subset_univ _) (sub ⟨ξ, k, rfl⟩))]

namespace Root.Zeta
variable (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {T : Lev D.K} {l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]}

theorem base_eq : Multivectors.base D.basic 1 Z.η = fun v i => L.site.δ (v, Z.σ v i) := funext₂ fun v i => DFunLike.ext _ _ (Z.η_eq v i)

theorem dense : Kur.Dense (K := fun v : D.B.PrimesAboveP D.K => v.K) C (fun v i => L.site.δ (v, Z.σ v i)) (fun v => onUnits (L.site.π v)) L.E :=
  let ⟨a, b, c⟩ := L.site.dense_hyp
  ⟨L.site.odd, a, ⟨fun v σ => (b.1 v σ).imp fun _ h _ => h _, fun v _ _ e => b.2 v ((Z.σ v).injective.ne e)⟩, c⟩

abbrev bd (v : D.B.PrimesAboveP D.K) : Blk.Bd (Z.𝔏.Fr v.K) := Z.𝔏.Bd v.K

theorem exists_scalar (t : Bool) (I : Finset (Lev D.K)) : ∃ u : ∀ χ, Multivectors.Position (Z.δ L χ) → A, ∀ T ∈ I, L.T ⊆ T.S → ∀ l, IsTame (T := T) l →
    ∀ᶠ χ in L.E.near C, ∀ x, InHalf Z.bd t x → ∀ m v,
      Lead (fun ξ : Disc p C => (T.edge D.B).val R.ι (Z.jetΘ T t) (χ.comp (L.proj T) * ξ.comp l)) m v →
      Lead (Z.along L l χ · x) m (u χ x * v) := by
  obtain ⟨S, a, b⟩ : ∃ S : Lev D.K, L.T ⊆ S.S ∧ ∀ T ∈ I, T.S ⊆ S.S := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨⟨_, L.level⟩, by simp⟩
    | cons T _ _ ih =>
      obtain ⟨S, a, b⟩ := ih
      exact ⟨⟨_, S.level.union T.level.1⟩, fun _ h => .inl (a h), (Finset.forall_mem_cons ..).2 ⟨fun _ => .inr, fun T m _ h => .inl (b T m h)⟩⟩
  obtain ⟨S', le, prim⟩ := Z.prim S
  obtain ⟨s, -, hs⟩ := Z.Z.boundary (Z.wide L (a.trans le)) fun t => by
    rw [Z.mv.Θ_eq _ (Z.mv.S₀_eq ▸ (Z.wide L (a.trans le)).sub), Edge.primitive_spec]; exact prim t
  choose! u hu using fun χ (x : Multivectors.Position (Z.δ L χ)) (h : InHalf Z.bd t x) => h.exists_mul
  refine ⟨fun χ x => u χ x * s t (fun v => χ.comp (onUnits (L.site.π v))) * algebraMap C A (χ (L.tor (cond t 1 Z.Z.y))),
    fun T mem sub l tame => ?_⟩
  have w := Z.wide L sub
  obtain ⟨r, -, lt, ball⟩ := ((Disc.affinoid (C := C)).comp l).subset_ball (p := p)
  filter_upwards [((L.isHom sub).tendsto C).eventually ((T.edge D.B).eventually_mul_ball
    ((((Fix.isHom_ofCl D.B T).tendsto C).eventually ((hs T.S ((b T mem).trans le) w).2.and (Z.mv.val_eq _ (Z.mv.S₀_eq ▸ w.sub) t))).and
      (Edge.val_map _ R.point (Fix.isHom_ofCl D.B T) (.id _) (Z.mv.isOver _ (Z.mv.S₀_eq ▸ w.sub) t))) lt)] with χ k x half m v lead
  rw [← one_smul C v]
  refine ((Lead.const _).mul (lead.smul (.of_approx (.apply (l (toTorus _ _ (cond t 1 Z.Z.y))))))).congr fun ξ mem => ?_
  obtain ⟨⟨⟨-, k⟩, e'⟩, e⟩ := k _ (ball_anti (Set.subset_univ _) (ball ⟨ξ, mem, rfl⟩))
  have val (g) : (χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _) (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g)) := by
    rw [← L.proj_apply sub]; rfl
  have loc (v) : ((χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _)).comp (Multivectors.localToClassGroup D.B D.K T.S v) = χ.comp (onUnits (L.site.π v)) :=
    DFunLike.ext _ _ fun x => (val (D.B.loc D.K v.emb (art _ x))).trans (by rw [tame, map_one, mul_one]; rfl)
  have same : Z.δ L χ = Multivectors.blk (Multivectors.base D.basic 1 Z.η) (Multivectors.localToClassGroup D.B D.K T.S) ((χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _)) := by
    rw [Z.base_eq L]; exact blk_eq fun v => DFunLike.congr_fun (loc v).symm
  rw [← same] at k
  rw [along, hu χ x half _ ((Z.Z.analytic _ w).alt _ _), k t, jetΘ, e, e']
  simp only [loc, val, RingHom.comp_id, Algebra.smul_def, Units.val_mul, map_mul]
  ring

abbrev Piece (t : Bool) (κ : FractionRing (L.E.𝔸 R.Λ)) (f : ∀ χ, Multivectors.Multi (Z.δ L χ)) : Prop :=
  Kur.Piece Z.bd t f R.ι (fun I => (Z.exists_scalar L t I).choose) κ

def cst : ℤ_[p] →+* Iwasawa R.Λ L.G := (algebraMap _ _).comp R.exists_padic.choose

theorem ev_cst (a) (χ : Chars L.G C) : ev R.ι (cst L a) χ = algebraMap C A (algebraMap ℚ_[p] C a) :=
  (ev_algebraMap ..).trans (R.exists_padic.choose_spec a)

variable {L} (h : L.geo.AreLines Q)

def κ (t : Bool) : Finset n → FractionRing (L.E.𝔸 R.Λ) := (Z.exists_generic L h t).choose
theorem κ_spec (t) : Z.IsGeneric L t Q (Z.κ h t) := (Z.exists_generic L h t).choose_spec

theorem exists_piece (c : L.Covers Q T) (tame : IsTame l) : ∃ f : ∀ χ, Multivectors.Multi (Z.δ L χ),
    (∀ χ, NoColl (Z.δ L χ) → ∀ x, Lead (Z.along L l χ · x) (Fintype.card n) (f χ x)) ∧
    ∀ t, Z.Piece L t (∑ J, cst L (dirMono Q l J) • Z.eul L Q T • Z.κ h t J) f := by
  choose a ov ex eq using fun t => Z.κ_spec h t T c
  have lead (t) := lead_val (C := C) (L.isHom c.sub) (.id R.Λ) R.point l (x := fun i => toTorus _ _ (inK _ (Q i).τ))
    (fun i => (L.proj_apply c.sub _).trans (L.tor_unr _ ⟨(Q i).w, h.not_mem i, by
      rw [inK, dif_pos (show _ ∈ D.K.toSubgroup from (h.deep i).isTau.1.2)]; exact (h.deep i).isTau.1.1⟩))
    (fun i => (L.proj_apply c.sub _).trans (h.frob i).1) (ov t) fun J => ev_cst L (dirMono Q l J)
  have key (t I m) := ((lead t).and ((Z.exists_scalar L t I).choose_spec T m c.sub l tame)).mono fun χ k x i =>
    k.2 x i (Fintype.card n) _ (by rw [ex t]; exact k.1)
  have an := Z.base_eq L ▸ Z.Z.analytic _ (Z.wide L c.sub)
  have hφ (v u) : (L.proj T).comp (Torus.ofCl _ _) (Multivectors.localToClassGroup D.B D.K T.S v u) = onUnits (L.site.π v) u := L.proj_apply c.sub _
  have hl (v u) : l.comp (Torus.ofCl _ _) (Multivectors.localToClassGroup D.B D.K T.S v u) = 1 := tame v _
  obtain ⟨f, hf⟩ := exists_lead an (Z.dense L) hφ hl ((key true {T} (by simp)).mono fun χ k x i => ⟨_, k x i⟩)
  refine ⟨f, hf, fun t => ⟨R.point, isReg_lead an (Z.dense L) hφ hl hf, _, ?_, ?_, (eventually_ge_atTop {T}).mono fun I m =>
    (key t I (by simpa using m)).mono fun χ k o x i => (hf χ o x).unique (k x i)⟩⟩
  · exact (Bdry.dagger (L.E.I R.Λ) (L.E.T R.Λ)).sum_mem fun J _ => isOver_smul _ (Edge.isOver_map _ _ (ov t J))
  · rw [map_sum]; exact Finset.sum_congr rfl fun J _ => by rw [← eq]; exact algebraMap.coe_smul ..

theorem chart {χ} (c : χ ∈ L.clean) : ∃ (e : Iwasawa R.Λ L.G) (f : Finset n → ∀ χ, Multivectors.Multi (Z.δ L χ)), IsUnit (ev R.ι e χ) ∧
    (∀ J χ, NoColl (Z.δ L χ) → Multivectors.Alt (f J χ)) ∧ ∀ t J, Z.Piece L t (e • Z.κ h t J) (f J) := by
  obtain ⟨T, cov, unit, dir⟩ := Z.exists_chart L h c
  choose l tame hl using fun J : Finset n => dir (fun i => if i ∈ J then 1 else 0) fun i => if i ∈ Jᶜ then 1 else 0
  choose f lead pc using fun J => Z.exists_piece h cov (tame J)
  have e (J J') : dirMono Q (l J) J' = if J' = J then 1 else 0 := by
    simp only [hl, Expansion.mono, Finset.prod_boole, ite_zero_mul_ite_zero, mul_one]
    exact if_congr ((and_congr .rfl Finset.compl_subset_compl).trans (Finset.Subset.antisymm_iff (s₁ := J') (s₂ := J)).symm) rfl rfl
  refine ⟨_, f, unit, fun J χ o x v i j k ne e => (lead J χ o x).unique
    (Lead.zero.congr fun _ _ => ((Z.Z.analytic _ (Z.wide L cov.sub)).alt _ _ x v i j k ne e).symm), fun t J => ?_⟩
  have := pc J t
  rwa [Finset.sum_eq_single J (fun _ _ ne => by rw [e, if_neg ne, map_zero, zero_smul]) (by simp), e, if_pos rfl, map_one, one_smul] at this

variable (L Q) in
theorem exists_form (χ J) : ∃ d : Multivectors.Multi (Z.δ L χ), ∀ h : L.geo.AreLines Q, χ ∈ L.site.off → ∀ (e : Iwasawa R.Λ L.G) f,
    Z.Piece L true (e • Z.κ h true J) f → ∀ x, f χ x = ev R.ι e χ * d x := by
  by_cases k : L.geo.AreLines Q ∧ χ ∈ L.clean
  swap; · exact ⟨0, fun h o => (k ⟨h, o.1⟩).elim⟩
  obtain ⟨e, f, ⟨u, hu⟩, -, pc⟩ := Z.chart k.1 k.2
  refine ⟨u⁻¹.1 • f J χ, fun h o e' f' pc' x => ?_⟩
  show f' χ x = ev R.ι e' χ * (u⁻¹.1 * f J χ x)
  rw [mul_left_comm, Units.eq_inv_mul_iff_mul_eq, hu]
  exact (pc'.smul e).unique ((pc true J).smul e') (smul_comm ..) (Z.dense L) (fun v i => o.2 (v, _)) x

variable (L Q) in
def form (χ) (J : Finset n) : Multivectors.Multi (Z.δ L χ) := (Z.exists_form L Q χ J).choose

variable {χ : Chars L.G C} (o : χ ∈ L.site.off)
include o

theorem form_spec {e : Iwasawa R.Λ L.G} {f J} (k : Z.Piece L true (e • Z.κ h true J) f) (x) : f χ x = ev R.ι e χ * Z.form L Q χ J x :=
  (Z.exists_form L Q χ J).choose_spec h o e f k x

include h
theorem isLead (x) : Z.IsLead L Q χ x (Z.form L Q χ · x) := fun T cov l tame => by
  obtain ⟨e, f, unit, -, pc⟩ := Z.chart h o.1
  obtain ⟨g, lead, k⟩ := Z.exists_piece h cov tame
  have off : NoColl (Z.δ L χ) := fun v i => o.2 (v, _)
  refine (congrArg _ (unit.mul_left_cancel ?_)).mp (lead χ off x)
  refine (((k true).smul e).unique (.sum Finset.univ_nonempty fun J => ((pc true J).smul (Z.eul L Q T)).smul (cst L (dirMono Q l J)))
    (Finset.smul_sum.trans (Finset.sum_congr rfl fun J _ => by rw [smul_comm e, smul_comm e])) (Z.dense L) off x).trans ?_
  rw [Finset.sum_apply, sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  show _ * (_ * f J χ x) = _
  rw [Z.form_spec h o (pc true J), ev_cst, Algebra.smul_def]; ring

theorem form_alt (J) : Multivectors.Alt (Z.form L Q χ J) := fun x v i j k ne eq => by
  obtain ⟨e, f, unit, alt, pc⟩ := Z.chart h o.1
  exact unit.mul_right_eq_zero.1 ((Z.form_spec h o (pc true J) x).symm.trans (alt J χ (fun v i => o.2 (v, _)) x v i j k ne eq))

theorem form_sub {m : Type} [Fintype m] [DecidableEq m] (i : m ↪ n) (J x) : Z.form L (Q ∘ i) χ J x = Z.form L Q χ (J.map i) x := by
  obtain ⟨e, f, unit, -, pc⟩ := Z.chart h o.1
  obtain ⟨h', eq⟩ := (Z.κ_spec h true).shrink h i
  exact unit.mul_left_cancel ((Z.form_spec h' o (by rw [eq _ (Z.κ_spec h' true)]; exact pc true _) x).symm.trans (Z.form_spec h o (pc true _) x))

end Root.Zeta

theorem Kur.exists_inv {S : Site p C A n} {χ₀ : S.X} {P : BallNeighbourhood χ₀} {f : S.X → A} (h : P.Reg f) (u : IsUnit (f χ₀)) :
    ∃ g : S.X → A, P.Reg g ∧ ∀ᶠ χ in P.ballZariskiNhds, g χ * f χ = 1 := by
  have : IsNoetherianRing A := .of_finite C A
  obtain ⟨N, nil⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have r : P.Reg fun χ => IsJet.r (C := C) (f χ) := Site.reg_linear h (IsJet.r (C := C)).toLinearMap
  have ne := (u.map (IsJet.r (C := C))).ne_zero
  refine ⟨_, (r.inv ne).smul (.sum (.range N) fun k _ => (P.regularFunctions₂ A).pow_mem ((BallNeighbourhood.Reg.const 1).sub ((r.inv ne).smul h)) k),
    (r.ne ne).mono fun χ e => ?_⟩
  have := geom_sum_mul_neg (1 - (IsJet.r (C := C) (f χ))⁻¹ • f χ) N
  rw [Ideal.mem_bot.1 (nil.le (Ideal.pow_mem_pow (x := 1 - (IsJet.r (C := C) (f χ))⁻¹ • f χ) (IsJet.nil (C := C) _ (by simp [e])) N))] at this
  simpa using this

theorem Kur.red_ne {S : Site p C A n} {w : S.Pos A} (h : LinearIndependent C (S.vec₀ w)) (k) : red C (w k) ≠ 0 :=
  fun e => h.ne_zero k (by simp [Site.vec₀, Site.vec, e])

theorem Kur.rescale {ν : Type} [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {X : Geo S} {Q : n → Marked p} {χ J} {w : S.Pos A}
    (ind : LinearIndependent C (S.vec₀ w)) (ac : X.Acyclic χ Q (S.vec₀ w) J) {a : S.Slot → C} (na : ∏ k, a k ≠ 0) :
    LinearIndependent C (S.vec₀ fun k => a k • w k) ∧ X.Acyclic χ Q (S.vec₀ fun k => a k • w k) J := by
  rw [show S.vec₀ (fun k => a k • w k) = fun k => a k • S.vec₀ w k from funext fun k => by
    simp only [Site.vec₀, Site.vec, map_smul, Pi.single_smul]]
  exact ⟨ind.units_smul fun k => .mk0 _ (Finset.prod_ne_zero_iff.1 na k (Finset.mem_univ _)),
    fun c k => ac c ⟨k.memCocycles, k.unr, k.loc.imp fun z k => ⟨Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))) k.1, k.2⟩⟩⟩

theorem Kur.exists_lift {S : Site p C A n} (F : S.Frames) (χ) (h : χ ∈ S.gen) (b : S.β) : ∃ e : (S.H b.1 → A) →ₗ[A] S.Block b χ,
    ∀ w ∈ S.Z b χ, ∀ x, (F.F b.1).shift (S.shift b χ) x = S.cls b χ w ↔ e w = x := by
  obtain ⟨e, he⟩ := F.exists_equiv h b
  have B := Site.basis h b
  refine ⟨e.toLinearMap ∘ₗ ∑ l, (LinearMap.proj (B.g l) : (S.H b.1 → A) →ₗ[A] A).smulRight ⟨_, B.mem l⟩, fun w hw x => ?_⟩
  rw [← he ⟨w, hw⟩, (F.shift_injective h b).eq_iff, eq_comm]
  exact Eq.congr_left (congrArg e (Subtype.ext (by simpa using BallNeighbourhood.self (B.span Classical.ofNonempty) w hw)))

namespace Root.Zeta
variable (Z : R.Zeta D) (L : R.Level D)

def slots : (Multivectors.Slot D.basic.N fun v : D.B.PrimesAboveP D.K => v.K) ≃ L.site.Slot where
  toFun a := ⟨(a.1, Z.σ a.1 a.2.1), a.2.2⟩
  invFun k := ⟨k.1.1, (Z.σ k.1.1).symm k.1.2, k.2⟩
  left_inv a := by dsimp only; rw [Equiv.symm_apply_apply]
  right_inv k := Sigma.ext (by simp) .rfl

theorem exists_pos (χ) (h : χ ∈ L.site.gen) : ∃ x : L.site.Pos A → Multivectors.Position (Z.δ L χ),
    (∀ y w, Z.Lies L χ y w ↔ (∀ k, w k ∈ L.site.Z k.1 χ) ∧ x w = y) ∧
    ∀ d : Multivectors.Multi (Z.δ L χ), ∃ d' : MultilinearMap A (fun k : L.site.Slot => L.site.H k.1.1 → A) A, ∀ w, d' w = d (x w) := by
  choose e he using Kur.exists_lift (Z.frames L) χ h
  exact ⟨fun w a => e (a.1, Z.σ a.1 a.2.1) (w (Z.slots L a)), fun y w => and_congr_right fun m =>
    ⟨fun k => funext fun a => (he _ _ (m (Z.slots L a)) _).1 (k a.1 a.2.1 a.2.2),
      fun k v i j => (he _ _ (m (Z.slots L ⟨v, i, j⟩)) _).2 (congrFun k ⟨v, i, j⟩)⟩,
    fun d => ⟨(MultilinearMap.domDomCongrLinearEquiv' A A (fun k : L.site.Slot => L.site.H k.1.1 → A) A (Z.slots L).symm).symm
      (d.compLinearMap fun a => e (a.1, Z.σ a.1 a.2.1)), fun _ => rfl⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_isKur (s : Z.Seed) : ∃ K, Z.IsKurihara₂ L K := by
  choose! x hx d hd using Z.exists_pos L
  have off := L.site.gen_subset_off
  have nc {χ} (o : χ ∈ L.site.off) : Kur.NoColl (Z.δ L χ) := fun v i => o.2 (v, _)
  refine ⟨{ D := fun Q χ => .pi fun J => d χ (Z.form L Q χ J), alt := ?_, sub := ?_, seed := ?_, hol := ?_, bdry := ?_ }, ?_⟩
  · rintro n _ _ Q h χ g w m ⟨v, i⟩ j k ne e
    obtain ⟨i, rfl⟩ := (Z.σ v).surjective i
    have l := ((hx χ g _ w).2 ⟨m, rfl⟩).2 v i
    exact funext fun J => (hd χ g _ w).trans (Z.form_alt h (off g) J _ v i j k ne
      ((Z.frames L).shift_injective g (v, Z.σ v i) ((l j).trans ((congrArg _ e).trans (l k).symm))))
  · exact fun Q e h χ g w _ J => (hd χ g _ w).trans ((Z.form_sub h (off g) e J _).trans (hd χ g _ w).symm)
  · intro n _ _ Q h χ g w m
    refine (s L n Q h χ g.1 (nc (off g)) _ w _ ((hx χ g _ w).2 ⟨m, rfl⟩) ?_).1 g
    exact (congrArg _ (funext fun J => hd χ g _ w)).mpr (Z.isLead h (off g) _)
  · intro n _ _ Q h χ₀ c P w hw J
    obtain ⟨e, f, unit, -, pc⟩ := Z.chart h (χ := χ₀) (c.elim (·.1) fun ⟨_, h⟩ => h.clean)
    choose a y ap ne sec eq using fun k => (Z.frames L).exists_isSec c (hw k)
    let Y (χ) : Multivectors.Position (Z.δ L χ) := fun k => y (Z.slots L k) χ
    obtain ⟨F, reg, hF⟩ := Site.hartogs c (P := P) (f := fun χ => f J χ (Y χ)) ⟨_, .const 1, one_ne_zero, fun χ m _ o =>
      ((pc true J).reg _ P.aff χ m (nc o) Y fun k => sec (Z.slots L k)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
    obtain ⟨inv, ri, hi⟩ := Kur.exists_inv (S := L.site) (P := P) (.of_hol (R.point.hol_ev e)) unit
    have ra : P.Reg fun χ => ∏ k, a k χ := Finset.prod_fn _ a ▸ (P.regularFunctions₂ C).prod_mem fun k _ => BallNeighbourhood.Reg.of_approx (ap k)
    have na : ∏ k, a k χ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => ne k
    refine ⟨_, (ra.inv na).smul (ri.mul reg), ?_⟩
    have hZ (k) := (hw k).mono (.of_forall ((Z.frames L).blocks.hi_le k.1))
    filter_upwards [hF, hi, ra.ne na, eventually_all.2 eq, eventually_all.2 fun k => (hZ k).2,
      Site.eventually_off c fun b => hZ ⟨b, 1, L.site.two_le _⟩] with χ hF hi na eq m o
    have lies : Z.Lies L χ (Y χ) fun k => a k χ • w χ k :=
      ⟨fun k => Submodule.smul_of_tower_mem _ _ (m k), fun v i j => eq (Z.slots L ⟨v, i, j⟩)⟩
    have key (o : χ ∈ L.site.off) : inv χ * F χ = Z.form L Q χ J (Y χ) := by
      rw [← hF o, Z.form_spec h o (pc true J), ← mul_assoc, hi, one_mul]
    refine ⟨fun g => ?_, fun ind ac => ?_⟩
    · rw [key (off g), ← ((hx χ g _ _).1 lies).2, ← hd χ g, eq_inv_smul_iff₀ na]
      exact (((d χ (Z.form L Q χ J)).restrictScalars C).map_smul_univ (a · χ) (w χ)).symm
    specialize o fun b => Kur.red_ne ind ⟨b, 1, L.site.two_le _⟩
    obtain ⟨ind, ac⟩ := Kur.rescale ind ac na
    rw [key o, Algebra.smul_def]
    exact ((inv_ne_zero na).isUnit.map _).mul ((s L n Q h χ o.1 (nc o) _ _ _ lies (Z.isLead h o _)).2 J ind ac)
  · intro n _ _ Q h t
    obtain ⟨χ₀, c⟩ := L.nonempty
    obtain ⟨e, f, unit, -, pc⟩ := Z.chart h c
    choose θ ov eq k using fun J => (pc t J).out
    obtain ⟨I, k⟩ := (eventually_all.2 k).exists
    refine ⟨θ, e, ov, fun nil => (nil.map (R.point.evHom χ₀)).not_isUnit unit, ?_, by rintro rfl; exact (Z.κ_spec h true).theta_mem_forms_fractionRing h eq⟩
    filter_upwards [eventually_all.2 k, eventually_all.2 ((Z.frames L).mem_span_h t)] with χ k half g w m
    exact ⟨_, fun J => (congrArg _ (hd χ g _ w)).trans ((Z.form_spec h (off g) (pc true J) _).symm.trans (k J (nc (off g)) (x χ w) fun a =>
      half _ g _ (m (Z.slots L a)) _ (((hx χ g _ w).2 ⟨fun k => Site.Blocks.half_le _ _ _ _ (m k), rfl⟩).2 a.1 a.2.1 a.2.2)))⟩
  · intro n _ _ Q h χ g y w l
    obtain ⟨-, rfl⟩ := (hx χ g y w).1 l
    exact (congrArg _ (funext fun J => hd χ g _ w)).mpr (Z.isLead h (off g) _)

end Root.Zeta
end ArtinSoluble.L.Crys
