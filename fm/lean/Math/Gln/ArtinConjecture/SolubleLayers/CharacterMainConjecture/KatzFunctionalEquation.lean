import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Level
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Series
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeFunctionalEquation

noncomputable section
namespace ArtinSoluble.C.Ord
open Ultra (HasLim hasLim_const_iff)
open Z (WittSubring IsFn IsFnSeq IsSetSeq)
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
  {star : Bool} {π : ℕ → Z.Form} {θ θ' : Iwasawa W (Cl K.toSubgroup T)} {X : ℕ → GQ → ℂ_[p]}

theorem exists_fin (hT : IsLevel K T) (ψ : Z.FiniteOrderCharacter p (Cl K.toSubgroup T)) :
    ∃ χ, IsPt T χ ∧ IsOfFinOrder χ ∧ (∀ g, up χ g = ψ.u (toCl _ T g)) ∧ ∀ x, ψ.ev (algebraMap W _) x = ev T W χ x := by
  obtain ⟨χ, pt, fin, e⟩ := exists_up (T := T) (ψ := ψ.u.comp (toCl K.toSubgroup T).toMonoidHom) (by
    obtain ⟨U, h⟩ := Z.adicCont_bot.1 ψ.adicCont
    exact ⟨hT, ((Z.isLocallyConstant_of_ker ⟨U, h⟩).comp_continuous (toCl _ T).continuous).isOpen_fiber 1,
      (Cl.exists_pow_mem U).imp fun n a => MonoidHom.ext fun g => (map_pow ψ.u _ _).symm.trans (h _ (a _)), fun w hw g hg => by simp [Z.unrOut_toCl w hw g hg]⟩)
  exact ⟨χ, pt, fin, DFunLike.congr_fun e, AlgHom.congr_fun (pt.eq_ev hT ⟨ψ.ev (algebraMap W _), by simp⟩ (by simp [e]))⟩

theorem eq_of_twists (hT : IsLevel K T) {η : Twist K} (pt : IsPt T η) (h : ∀ χ, IsPt T χ → IsOfFinOrder χ → ev T W (η / χ) θ = ev T W (η / χ) θ') : θ = θ' := by
  refine Z.ext_of_ev (p := p) (P := (· = algebraMap W _)) (by simp) ?_
  rintro _ rfl ψ
  obtain ⟨χ, pχ, fin, -, e⟩ := exists_fin (W := W) hT ψ
  rw [e, e, ← sub_eq_zero, ← map_sub]
  obtain ⟨A, hA⟩ := SpreadingBranches.Chart.exists_of_pt hT pt
  obtain ⟨ξ₀, rfl⟩ := (hA η).1 ⟨pt, fun _ _ => rfl⟩
  obtain ⟨s, -, hs⟩ := Crit.exists_comul W hT (γ := A.q.comp (toCl _ T)) fun w hw g hg => by simp [Z.unrOut_toCl w hw g hg]
  replace hs := fun ξ => hs χ pχ ξ (θ - θ')
  generalize (s (θ - θ')).map (ev T W χ).toRingHom = a at hs
  obtain rfl : a = 0 := PointsOnArcs.eq_zero (hs 1).1 ξ₀ fun ξ f => by
    have := hs (ξ₀ * ξ)
    rw [show χ * (ξ₀ * ξ).comp (A.q.comp (toCl _ T)) = A.pt 1 ξ₀ / (A.pt 1 ξ⁻¹ / χ) from DFunLike.ext _ _ fun g => by
      rw [tdiv, tdiv, A.pt_one, A.pt_one, ← div_mul, mul_div_mul_left_eq_div, mul_comm _ (χ g)]; exact congrArg (χ g * ·) (div_inv_eq_mul (ξ₀ _) (ξ _)).symm,
      map_sub, h _ (pt_div (A.isPt _ _) pχ) (div_eq_mul_inv _ χ ▸ (A.pt_fin 1 f.inv).mul fin.inv), sub_self] at this
    exact this.2
  rw [← mul_one χ]; exact (hs 1).2.unique (by simp)

theorem val_katz {π : Z.Form} (a : π.IsPadicAvatar B.ι 1) {S I μ χ} (h : B.IsKatz star π S I μ) (c : Z.IsChar π.G S χ) (al : IsAlg B π.G χ k)
    (crit : (Typ.katz B star).Crit k) : (Typ.katz B star).val π.G S I χ = μ χ := by
  obtain ⟨π', eq, av, wt⟩ := al
  rw [(h.val _ π' c ⟨eq, ⟨π', eq, av⟩, ?_⟩ fun g => ?_).2, ← eq, Typ.val_eq av]
  · rfl
  · filter_upwards [a.frob, av.frob] with v x y φ fr
    simp [x φ fr, y φ (eq ▸ fr)]
  · have : 1 ≤ k g ↔ g ∈ B.type star := crit g
    simp [wt, ← this] <;> omega

theorem exists_twists (ht : t.Good) (hK : t.Over K) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) : ∃ η e : Twist K, IsPt (pPlaces p) η ∧ IsPt (pPlaces p) e ∧
    (∀ g, ((η g : Qp p) : ℂ_[p]) = t.eta (toAbsoluteGalois p g)) ∧ ∀ g, (up e g : 𝕌 p) = Z.ofZp p (eps p g) := by
  have iff : ∀ a : ℤ_[p], a.toZMod = 1 ↔ (p : ℤ_[p]) ∣ a - 1 := fun a => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one]
  let N : OpenSubgroup GQ := ⟨(PadicInt.toZMod.toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp (Cheb.padicCyclotomicCharacter₂ p : GQ →* _))).ker, by
    convert isOpen_lt ((MixedFunctionalEquation.continuous_cyc (p := p)).sub (continuous_const (y := 1))).norm (continuous_const (y := 1))
    refine Set.ext fun g => (iff _).trans ((PadicInt.norm_lt_one_iff_dvd _).symm.trans ?_)
    change _ ↔ ‖cyc p g - 1‖ < 1
    rw [MixedFunctionalEquation.cyc_eq, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']; rfl⟩
  let L : LimitField p := (t.k ⊓ N).comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous
  have le : K ≤ L := fun g h => ⟨hK g h, (iff _).2 (mu g h)⟩
  have hL : t.Over L := fun _ h => h.1
  obtain ⟨η, e, a, b, c, -, d, -⟩ := exists_eta (exists_frame ht hL).some ht hL
    (fun g (h : toAbsoluteGalois p g = 1) => show toAbsoluteGalois p g ∈ t.k ⊓ N from h ▸ one_mem _) (fun g h => (iff _).1 h.2) (exists_frame ht.bar hL).some
  exact ⟨η.comp (Z.incl le), e.comp (Z.incl le), ⟨a.unr.incl le, fun _ => a.pro _⟩, ⟨b.unr.incl le, fun _ => b.pro _⟩, fun _ => c _, fun _ => d _⟩

variable (B T π k χ X) in
structure IsLim : Prop where
  pt : IsPt T χ
  lim : IsFnSeq (fun g => emb (χ g : Qp p)) X
  char : ∀ᶠ m in NatHyperfilter, Z.IsChar (π m).G (MixedFunctionalEquation.sq T m) (X m)
  alg : ∀ᶠ m in NatHyperfilter, IsAlg B (π m).G (X m) k

variable (B star π k θ) in
def Interp (I : ℕ → Set QPlace) : Prop :=
  ∀ χ X, IsLim B T k χ π X → HasLim (fun m => (Typ.katz B star).val (π m).G (MixedFunctionalEquation.sq T m) (B.P star ∪ I m) (X m)) (ev T W χ θ)

theorem setSeq_p : IsSetSeq (pPlaces p) fun _ => {v | v.char = p} := fun v =>
  (Place.char_ofSeq (p := p) v).congr_left.trans (Filter.Germ.coe_eq (g := fun _ => p))

section
variable (s : Z.Seq B K π T) (hW : ∀ c : ℕ → WittSubring p, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
include s hW

theorem exists_unit (γ : ℕ → GQ →₀ WittSubring p) (h : ∀ᶠ m in NatHyperfilter, (∀ g ∈ (γ m).support, g ∈ (π m).G) ∧ ‖(γ m).sum fun _ a => (a : ℂ_[p])‖ = 1) :
    ∃ u, IsUnit u ∧ ∀ k (χ : Twist K) X, IsLim B T k χ π X → HasLim (fun m => (γ m).sum fun g a => a * X m g) (ev T W χ u) := by
  have := zpFinite s.level
  obtain ⟨μ, e⟩ : ∃ μ : ℕ → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ m f, μ m f = (γ m).sum fun g a => a * f g :=
    ⟨fun m => (γ m).sum fun g a => a.1 • .proj g, by simp [Finsupp.sum]⟩
  obtain ⟨u, H⟩ := Zeta.Flip.Join.exists_limit (μ := μ) s.field s.level (MixedFunctionalEquation.sq_spec s.level.1) hW (h.mono fun m h f _ => e m f ▸
    ⟨fun r b => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (b 1 (one_mem _))) fun g a =>
      (norm_mul_le_of_le (Crit.wr_le_integers (γ m g).2) (b g (h.1 g a))).trans (one_mul r).le, fun b => sum_mem fun g a => mul_mem (γ m g).2 (b g (h.1 g a))⟩)
  simp only [e] at H
  have one : IsPt T (1 : Twist K) := ⟨fun _ _ _ _ => rfl, by simp⟩
  exact ⟨u, by_contra fun n => (one.norm_lt s.level n).ne (tendsto_nhds_unique (H 1 1 one (fun _ _ => by simpa using HasLim.const (1 : ℂ_[p]))
      (.of_forall fun _ => ⟨continuousOn_const, by simp, by simp⟩)).tendsto_norm (tendsto_nhds_of_eventually_eq (h.mono fun m h => by simpa using h.2))),
    fun k χ X a => H χ X a.pt a.lim (a.char.mono fun _ h => h.isFn)⟩

variable (av : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1)
include av

theorem exists_interp (crit : (Typ.katz B star).Crit k) :
    ∃ θ : Iwasawa W _, B.IsMeas star π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ ∧ Interp B k star π θ fun _ => ∅ := by
  have := zpFinite s.level
  have hS := MixedFunctionalEquation.sq_spec s.level.1
  obtain ⟨F, F1, F2, F3⟩ := Z.WittSubring.exists_field (p := p)
  obtain ⟨θ, H⟩ := Zeta.Flip.Join.exists_limit (μ := fun m => B.katz star (π m) (MixedFunctionalEquation.sq T m)) s.field s.level hS hW (by
    filter_upwards [av, s.ae_le, s.modulus star hS] with m a le mod f hf
    have b := (s.z.isKatz star _ _ _ le mod).bound f hf
    refine ⟨b, fun h => F3 _ (s.z.rational star _ _ _ le mod F F1 F2 (fun v _ => ⟨(trivial_euler a v).1, fun i => ?_⟩) _ hf h) (b 1 fun g a => Crit.wr_le_integers (h g a))⟩
    rw [show (π m).H B.ι v = (1 - .X : Polynomial F).map F.subtype by simp [Z.Form.H, (trivial_euler a v).2], Polynomial.coeff_map]
    exact Subtype.prop _)
  refine ⟨θ, (s.isMeas_iff (.const 1) Z.unrOut_toCl).2 fun ψ => ?_, fun χ X a => (H χ X a.pt a.lim (a.char.mono fun _ h => h.isFn)).congr ?_⟩
  · obtain ⟨χ, pt, -, e1, e2⟩ := exists_fin (W := W) s.level ψ
    have fn := pt.unr.isLimFn.comp ((AddMonoidHomClass.isometry_of_norm emb PointsOnArcs.norm_emb).continuous.comp Units.continuous_val)
    obtain ⟨f, a, b⟩ := fn.exists_seq s.field hS
    simp only [← e1, e2, one_mul]
    exact (H χ f pt a b).unique (s.hasLim star fn.cont hS a b)
  filter_upwards [av, s.ae_le, s.modulus star hS, a.char, a.alg] with m a le mod c al
  rw [Set.union_empty, val_katz a (s.z.isKatz star _ _ _ le mod) c al crit]; rfl

theorem Interp.step (crit : (Typ.katz B star).Crit k) {I} (h : Interp B k star π θ I) (hU : IsPrimeSet K U) (hI : IsSetSeq U I) (sub : U ⊆ T \ pPlaces p)
    {v} (hv : Place.ofSeq p v ∈ T \ pPlaces p) (nv : Place.ofSeq p v ∉ U) (deep : (Place.ofSeq p v).IsDeep K) :
    ∃ u, IsUnit u ∧ Interp B k star π (u * θ) fun m => I m ∪ Z.primeOf (π m).G (v m) := by
  have ne : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p := (setSeq_p.not_mem v).1 hv.2
  have lim : Tendsto (fun m => ((v m).char : ℂ_[p]) ^ Z.resDeg (π m).G (v m)) NatHyperfilter (𝓝 1) := by
    obtain ⟨φ, a, b⟩ := s.field.exists_frob v
    have e : Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p (ofSeq p φ)) = 1 := (b.isDeep_iff hv.2).1 deep
    have e : cyc p (ulim φ) = 1 := by rw [← toAbsGaloisRat_ofSeq (p := p), MixedFunctionalEquation.cyc_eq, e]; simp
    have := ((MixedFunctionalEquation.continuous_cyc.tendsto' _ _ e).comp (tendsto_ultralimit φ)).inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr' ?_
    filter_upwards [a, ne] with m ⟨_, f, f1, f2⟩ ne
    have := Cheb.padicCyclotomicCharacter_inertia ne f2
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    refine inv_eq_of_mul_eq_one_right ?_
    simpa [MixedFunctionalEquation.cyc_eq, ← this, mul_pow] using congrArg (fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a ^ Z.resDeg (π m).G (v m)) (Cheb.padicCyclotomicCharacter_frobenius ne f1)
  choose! γ c y γ1 y1 mass eq using fun m (ne : (v m).char ≠ p) => (Typ.good_katz B star).val_tame (G := (π m).G) (π m).K.fixingSubgroup_isOpen ne
  obtain ⟨u, hu, H⟩ := exists_unit s hW γ (ne.mono fun m n => ⟨fun _ a => (γ1 m n a).2, mass m n⟩)
  refine ⟨u, hu, fun χ X a => ?_⟩
  have near : ∀ {f g : ℕ → ℂ_[p]} {y : 𝕌 p}, HasLim f y → Tendsto (fun m => g m - f m) NatHyperfilter (𝓝 0) → HasLim g y := fun a b => by
    simpa using a.add (hasLim_const_iff.2 b)
  rw [map_mul]
  refine near ((H k χ X a).mul (h χ X a)) (squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 lim))
  have out : ∀ {V}, IsStable K.toSubgroup V → V ⊆ T → Place.ofSeq p v ∉ V → V ⊆ T \ (Place.ofSeq p v).prime K := fun st le n w m =>
    ⟨le m, fun ⟨g, hg, e⟩ => n (by simpa [← e] using st _ (inv_mem hg) _ m)⟩
  have hS : IsLevel K (T \ (Place.ofSeq p v).prime K) :=
    ⟨s.level.1.diff (Place.isPrimeSet_prime ..).stable, out (isLevel_pPlaces _).stable s.level.2 hv.2⟩
  obtain ⟨S, sS⟩ := s.field.exists_setSeq hS.1
  have sT := sS.union (s.field.prime v)
  rw [Set.diff_union_of_subset (by rintro _ ⟨g, hg, rfl⟩; exact s.level.stable g hg _ hv.1)] at sT
  have pro : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ‖X m g - 1‖ < 1 := Z.los_eventually_forall fun g hg => ((a.lim g ((s.field g).2 hg)).sub (.const 1)).tendsto_norm.eventually_lt_const (by
    rw [map_one, ← map_one emb, ← map_sub, PointsOnArcs.norm_emb]; exact a.pt.pro _)
  have tame : ∀ᶠ m in NatHyperfilter, ∀ w ∈ I m, w.char ≠ p := Z.los_eventually_forall fun w h => (setSeq_p.not_mem w).1 (sub ((hI w).2 h)).2
  filter_upwards [ne, av, s.ae_le, a.char, a.alg, pro, tame, MixedFunctionalEquation.sq_eq sT, (s.of_level hS).modulus star sS, setSeq_p.subset sS hS.2, hI.isFinPl s.field hU,
    hI.subset sS (out hU.stable (fun _ h => (sub h).1) nv), (sS.not_mem v).1 fun h => h.2 (Place.mem_prime_self ..)] with m ne av le ch al pro tame e mod ab fin IS nS
  replace IS := Set.union_subset mod.sub IS
  rw [e] at ch ⊢
  rw [← Set.union_assoc, eq m ne _ _ _ k ⟨mod.finS, ab⟩ IS nS ch al crit fun g h => pro g h.2, add_sub_cancel_left]
  split_ifs with un
  swap; · simp
  have le1 : ∀ g ∈ (π m).G, ‖X m g‖ ≤ 1 := fun g h => by simpa using (IsUltrametricDist.norm_add_le_max _ 1).trans (max_le (pro g h).le norm_one.le)
  have katz := s.z.isKatz star (π m) (S m) (B.P star ∪ I m) le ⟨mod.finS, ⟨fun g h w => Or.imp (mod.finT.stable g h w) (fin.stable g h w),
    Set.image_union .. ▸ mod.finT.finite.union fin.finite⟩, Set.subset_union_left, IS,
    fun w h => ⟨(mod.ConjugatePlaces_subset h).1, not_or.2 ⟨(mod.ConjugatePlaces_subset h).2, fun a => tame w a (Z.char_of_mem_placesOf h)⟩⟩⟩
  rw [val_katz av katz un al crit]
  exact (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (Crit.wr_le_integers (c m).2)) (le1 _ (y1 m ne).2)) (katz.bound _ un.isFn 1 le1)).trans (by simp)

variable (star) in
theorem functionalEquation_coefficient (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (deep : ∀ w ∈ T \ pPlaces p, w.IsDeep K) {d} (hd : IsDagger (W := W) (K := K) (T := T) d) :
    ∃ θ θ', B.IsMeas star π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ ∧ B.IsMeas (!star) π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ' ∧ Associated θ (d θ') := by
  have hT := s.level
  have hS := MixedFunctionalEquation.sq_spec hT.1
  have ht := Typ.good_katz B star
  have bar : (Typ.katz B star).bar = .katz B (!star) := by cases star <;> simp [Typ.bar, Typ.katz, Z.Base.type, Set.ext_iff]
  obtain ⟨k, crit, alg⟩ : ∃ k, (Typ.katz B star).Crit k ∧ IsAlg B B.E (Typ.katz B star).eta k :=
    ⟨_, fun g => by by_cases h : g ∈ (Typ.katz B star).Φ <;> simp [h], ht.isEta.alg⟩
  have crit' : (Typ.katz B (!star)).Crit (1 - k) := bar ▸ fun g => .trans (show 1 ≤ 1 - k g ↔ _ by omega) (crit g).not
  obtain ⟨θ, m, i⟩ := exists_interp s hW av crit
  obtain ⟨θ', m', i'⟩ := exists_interp s hW av crit'
  obtain ⟨u, I, hu, hI, i'⟩ := MixedFunctionalEquation.induct (K := K) (I := ∅) (fun U => ∃ u I, IsUnit u ∧ IsSetSeq U I ∧ Interp B (1 - k) (!star) π (u * θ') I)
    (by simpa using hT.1.diff hT.stable) (hT.1.diff (isLevel_pPlaces _).stable) (fun w _ => Crit.exists_seq K w)
    ⟨1, fun _ => ∅, isUnit_one, fun _ => (eventually_const (p := False)).symm, by rwa [one_mul]⟩ fun U v hU sub a n _ ⟨u, I, hu, hI, h⟩ =>
      (h.step s hW av crit' hU hI (by rwa [Set.empty_union] at sub) a n (deep _ a)).elim fun r h =>
        ⟨r * u, _, h.1.mul hu, hI.union (s.field.prime v), mul_assoc r u θ' ▸ h.2⟩
  have eI := hI.unique (T' := fun m => MixedFunctionalEquation.sq T m \ {v | v.char = p}) fun v => by
    rw [Set.empty_union]; exact (and_congr (hS v) (setSeq_p.not_mem v)).trans eventually_and.symm
  have op : ∀ m, IsOpen ((π m).G : Set GQ) := fun m => (π m).K.fixingSubgroup_isOpen
  have lev := s.ae_le.and (Zeta.LimitFieldCharacters.ae_lev s.field hS hT)
  obtain ⟨c, fe⟩ := (lev.mono fun m h => (Subtype.exists' (p := (· ∈ WittSubring p))).1 (bex_def.2 (ht.val_functional_equation (I := B.P star) (op m) h.1 h.2 (B.isModulus star h.1 h.2.1 h.2.2).finT
    (B.isModulus star h.1 h.2.1 h.2.2).sub crit))).choice
  obtain ⟨y, fe'⟩ := (eventually_and.1 fe).2.choice
  obtain ⟨r, hr, H⟩ := exists_unit s hW (fun m => .single (y m) (c m)) ((fe.and fe').mono fun m h =>
    ⟨fun g a => Finset.mem_singleton.1 (Finsupp.support_single_subset a) ▸ h.2.1, by simpa using h.1.1⟩)
  suffices e : θ = r * d (u * θ') from ⟨θ, θ', m, m', by rw [e, map_mul, ← mul_assoc]; exact associated_unit_mul_left _ _ (hr.mul (hu.map d))⟩
  obtain ⟨η, e, pη, pe, eη, ee⟩ := exists_twists ht s.le_E mu
  have const : ∀ {χ : Twist K} {f k}, IsPt (pPlaces p) χ → IsAlg B B.E f k → Z.IsChar B.E {v | v.char = p} f →
      (∀ g, emb (χ g : Qp p) = algebraMap ℂ_[p] _ (f (toAbsoluteGalois p g))) → IsLim B T k χ π fun _ => f := fun pt a c e =>
    ⟨pt_mono pt hT.2, fun g h => by
      simp only [e]; exact hasLim_const_iff.2 ((c.cont.continuousAt (B.E.isOpen.mem_nhds (s.le_E _ h))).tendsto.comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit g)),
      lev.mono fun m ⟨le, l⟩ => ⟨c.cont.mono le, c.one, fun a x b y => c.mul a (le x) b (le y), fun v n i x => c.unr v (n ∘ l.above v) i (le x)⟩,
      lev.mono fun m h => a.res h.1 (op m)⟩
  have div : ∀ {χ ψ : Twist K} {X Y k l}, IsLim B T k χ π X → IsLim B T l ψ π Y → IsLim B T (k - l) (χ / ψ) π (X / Y) := fun {χ ψ X Y k l} a b => by
    refine ⟨pt_div a.pt b.pt, fun g h => ?_, (a.char.and b.char).mono fun m ⟨a, b⟩ =>
      ⟨a.cont.div b.cont fun g hg z => by simpa [b.one, z] using b.mul g hg _ (inv_mem hg), by simp [a.one, b.one],
        fun x hx y hy => by simp only [Pi.div_apply, a.mul x hx y hy, b.mul x hx y hy, div_mul_div_comm], fun v n i x y => by simp [a.unr v n i x y, b.unr v n i x y]⟩,
      (a.alg.and b.alg).mono fun m h => by simpa [div_eq_mul_inv, sub_eq_add_neg] using h.1.mul (h.2.zpow (-1))⟩
    beta_reduce
    rw [tdiv, div_eq_mul_inv (χ _), ← map_inv, Units.val_mul, map_mul]
    refine ((a.lim g h).mul (b.lim.of_eq g⁻¹ ⟨_, h⟩⁻¹ (map_inv _ _))).congr ((b.char.and ((s.field g).1 h)).mono fun m h => ?_)
    simp [div_eq_mul_inv, eq_inv_of_mul_eq_one_right ((h.1.mul _ h.2 _ (inv_mem h.2)).symm.trans (by rw [mul_inv_cancel, h.1.one]))]
  refine eq_of_twists hT (pt_mono pη hT.2) fun ψ pt fin => ?_
  obtain ⟨n, n0, pow⟩ := PointsOnArcs.fin_iff.1 fin
  replace pow : ∀ g, MixedFunctionalEquation.cc ψ g ^ n = 1 := fun g => by rw [← map_pow, MixedFunctionalEquation.cc_eq_one, map_pow, pow]
  obtain ⟨Y, ch, eY⟩ := Z.exists_charSeq (MixedFunctionalEquation.cc ψ) ((IsLocallyConstant.iff_continuous _).2 ((MixedFunctionalEquation.continuous_cc ψ).subtype_mk
    (p := (· ∈ Polynomial.nthRootsFinset n (1 : ℂ_[p]))) fun g => (Polynomial.mem_nthRootsFinset n0 _).2 (pow g)) |>.comp Subtype.val)
    (fun w hw g hg => MixedFunctionalEquation.cc_eq_one.2 (pt.unr w hw g hg)) s.field hS
  have pY : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, Y m g ^ n = 1 := Z.los_eventually_forall fun g h => (eY g ⟨_, (s.field g).2 h⟩ rfl).mono fun m e => e ▸ pow _
  have a := div (const pη alg ht.isEta.char fun g => congrArg (algebraMap ℂ_[p] (𝕌 p)) (eη g)) (l := 0)
    ⟨pt, .of_exact eY, ch, (ch.and pY).mono fun m h => .of_finite (op m) { h.1 with unr := by simp } n0 h.2⟩
  rw [sub_zero] at a
  generalize η / ψ = χ, (fun _ => (Typ.katz B star).eta) / Y = X at a ⊢
  have b := div (const pe (isAlg_cyc.res le_top B.E.isOpen) ⟨MixedFunctionalEquation.continuous_cyc.continuousOn, by simp [MixedFunctionalEquation.cyc_eq], by simp [MixedFunctionalEquation.cyc_eq],
    fun v n i _ h => by simp [MixedFunctionalEquation.cyc_eq, Cheb.padicCyclotomicCharacter_inertia (p := p) n h]⟩ fun g => (ee g).trans (by rw [MixedFunctionalEquation.cyc_eq]; rfl)) a
  have dual : ∀ x, ev T W χ (d x) = ev T W (e / χ) x := AlgHom.congr_fun (b.pt.eq_ev hT ((ev T W χ).comp d.toAlgHom) fun g => by
    change ev T W χ (d _) = _
    rw [hd, map_mul, AlgHom.commutes, Coef.zp, ← ee, ← map_inv, a.pt.ev_of hT]; simp [up, tdiv]; rfl)
  rw [map_mul, dual]
  refine (i χ X a).unique (((H k χ X a).mul (i' _ _ b)).congr ?_)
  filter_upwards [fe', eI, a.char, a.alg, s.modulus star hS] with m fe eI ch al mod
  rw [Set.union_empty, fe.2 _ ch al, bar, Finsupp.sum_single_index (by simp), eI]
  congr 2
  refine (Set.union_subset mod.ConjugatePlaces_subset fun v h => ⟨h.1, fun a => h.2 (Z.char_of_mem_placesOf a)⟩).antisymm fun v h => or_iff_not_imp_left.2 fun n => ⟨h.1, fun c => ?_⟩
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace c
  have := h.2
  rw [Zeta.Flip.Join.mem_P] at n this
  clear * - n this; cases star <;> simp_all

end

end ArtinSoluble.C.Ord
