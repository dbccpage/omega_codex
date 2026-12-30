import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.FunctionalEquationLimits
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.KatzFunctionalEquation

open ArtinSoluble ArtinSoluble.C ArtinSoluble.C.Ord
open Ultra (HasLim hasLim_const_iff)
open ArtinSoluble.Z (WittSubring IsFn IsFnSeq IsSetSeq)
open Mix Wt0 Iwasawa System Filter Topology Lines
open ArtinSoluble.Z (Twist Coords)
open PadicHodge (Qp)
open ArtinAllFieldsProofs.C (Seq1 RankOneKatzMeasure)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {K : LimitField p} {T U : Set (Place p)}
  {k : GQ → ℤ} {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W]
  [Coef p W] {star : Bool} {π : ℕ → Z.Form} {θ : Iwasawa W (Cl K.toSubgroup T)}

theorem exists_isUnit_hasLim_rank_one (s : Seq1 B K π T)
    (hW : ∀ c : ℕ → WittSubring p, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (γ : ℕ → GQ →₀ WittSubring p)
    (h : ∀ᶠ m in NatHyperfilter, (∀ g ∈ (γ m).support, g ∈ (π m).G) ∧ ‖(γ m).sum fun _ a => (a : ℂ_[p])‖ = 1) :
    ∃ u, IsUnit u ∧ ∀ k (χ : Twist K) X, IsLim B T k χ π X →
      HasLim (fun m => (γ m).sum fun g a => a * X m g) (ev T W χ u) := by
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

theorem exists_interp1 (z : RankOneKatzMeasure B) (s : Seq1 B K π T)
    (hW : ∀ c : ℕ → WittSubring p, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (av : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) (crit : (Typ.katz B star).Crit k) :
    ∃ θ : Iwasawa W _, B.IsMeas star π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ ∧ Interp B k star π θ fun _ => ∅ := by
  have := zpFinite s.level
  have hS := MixedFunctionalEquation.sq_spec s.level.1
  obtain ⟨F, F1, F2, F3⟩ := Z.WittSubring.exists_field (p := p)
  obtain ⟨θ, H⟩ := Zeta.Flip.Join.exists_limit (μ := fun m => B.katz star (π m) (MixedFunctionalEquation.sq T m)) s.field s.level hS hW (by
    filter_upwards [av, ae_le s, modulus s star hS] with m a le mod f hf
    have b := (z.isKatz star _ _ _ a.rank le mod).bound f hf
    refine ⟨b, fun h => F3 _ (z.rational star _ _ a.rank le mod F F1 F2 (fun v _ => ⟨(trivial_euler a v).1, fun i => ?_⟩) _ hf h) (b 1 fun g a => Crit.wr_le_integers (h g a))⟩
    rw [show (π m).H B.ι v = (1 - .X : Polynomial F).map F.subtype by simp [Z.Form.H, (trivial_euler a v).2], Polynomial.coeff_map]
    exact Subtype.prop _)
  refine ⟨θ, (isMeas_iff z s (.const 1) Z.unrOut_toCl).2 fun ψ => ?_, fun χ X a => (H χ X a.pt a.lim (a.char.mono fun _ h => h.isFn)).congr ?_⟩
  · obtain ⟨χ, pt, -, e1, e2⟩ := exists_fin (W := W) s.level ψ
    have fn := pt.unr.isLimFn.comp ((AddMonoidHomClass.isometry_of_norm emb PointsOnArcs.norm_emb).continuous.comp Units.continuous_val)
    obtain ⟨f, a, b⟩ := fn.exists_seq s.field hS
    simp only [← e1, e2, one_mul]
    exact (H χ f pt a b).unique (hasLim z s star fn.cont hS a b)
  filter_upwards [av, ae_le s, modulus s star hS, a.char, a.alg] with m a le mod c al
  rw [Set.union_empty, val_katz a (z.isKatz star _ _ _ a.rank le mod) c al crit]; rfl

theorem interp_step (z : RankOneKatzMeasure B) (s : Seq1 B K π T)
    (hW : ∀ c : ℕ → WittSubring p, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (av : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) (crit : (Typ.katz B star).Crit k) {I} (h : Interp B k star π θ I)
    (hU : IsPrimeSet K U) (hI : IsSetSeq U I) (sub : U ⊆ T \ pPlaces p)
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
  obtain ⟨u, hu, H⟩ := exists_isUnit_hasLim_rank_one s hW γ (ne.mono fun m n => ⟨fun _ a => (γ1 m n a).2, mass m n⟩)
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
  filter_upwards [ne, av, ae_le s, a.char, a.alg, pro, tame, MixedFunctionalEquation.sq_eq sT, modulus (of_level s hS) star sS, setSeq_p.subset sS hS.2, hI.isFinPl s.field hU,
    hI.subset sS (out hU.stable (fun _ h => (sub h).1) nv), (sS.not_mem v).1 fun h => h.2 (Place.mem_prime_self ..)] with m ne av le ch al pro tame e mod ab fin IS nS
  replace IS := Set.union_subset mod.sub IS
  rw [e] at ch ⊢
  rw [← Set.union_assoc, eq m ne _ _ _ k ⟨mod.finS, ab⟩ IS nS ch al crit fun g h => pro g h.2, add_sub_cancel_left]
  split_ifs with un
  swap; · simp
  have le1 : ∀ g ∈ (π m).G, ‖X m g‖ ≤ 1 := fun g h => by simpa using (IsUltrametricDist.norm_add_le_max _ 1).trans (max_le (pro g h).le norm_one.le)
  have katz := z.isKatz star (π m) (S m) (B.P star ∪ I m) av.rank le ⟨mod.finS, ⟨fun g h w => Or.imp (mod.finT.stable g h w) (fin.stable g h w),
    Set.image_union .. ▸ mod.finT.finite.union fin.finite⟩, Set.subset_union_left, IS,
    fun w h => ⟨(mod.ConjugatePlaces_subset h).1, not_or.2 ⟨(mod.ConjugatePlaces_subset h).2, fun a => tame w a (Z.char_of_mem_placesOf h)⟩⟩⟩
  rw [val_katz av katz un al crit]
  exact (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le le_rfl (Crit.wr_le_integers (c m).2)) (le1 _ (y1 m ne).2)) (katz.bound _ un.isFn 1 le1)).trans (by simp)

end ArtinAllFieldsLemmas.KatzFunctionalEquation
