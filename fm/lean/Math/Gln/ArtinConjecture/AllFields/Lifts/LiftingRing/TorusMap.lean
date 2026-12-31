import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.LocalCharacters
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.FiniteAlgebraCharacters
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
variable {O : Type} [CommRing O] [PComplete p O] {f : 𝒴 n b S →+* R} {x x' : Pt O (T.Tor (n + 1)) R} {z : 𝒴 n b S →+* k}

instance isCNL_liftingRing_quotient_ker [Nontrivial R] : IsCNL (𝒴 n b S ⧸ RingHom.ker f) := 
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top f)
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
instance pComplete_closure [Nontrivial R] : PComplete p (𝒴 n b S ⧸ RingHom.ker f) := 
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := RingHom.ker f))
  .of_mem (maximalIdeal _) ((isLocLift_universalLift n b S).map (Ideal.Quotient.mk (RingHom.ker f))).2
theorem coe_chars (t : (pt f).t = 0) (i g) : (chars f i g).1 = Ideal.Quotient.mk _ ((universalLift n b S).χ i g) := by
  let _ := f.toAlgebra
  refine Classical.epsilon_spec (p := fun χ : F.G →* (𝒴 n b S ⧸ RingHom.ker f)ˣ => ∀ g, (χ g).1 = Ideal.Quotient.mk _ ((universalLift n b S).χ i g))
    ⟨MonoidHom.toHomUnits ⟨⟨fun g => Ideal.Quotient.mk _ ((universalLift n b S).χ i g), by simp [GPt.χ, (isLocLift_universalLift n b S).one]⟩, fun g h => f.kerLift_injective ?_⟩, fun _ => rfl⟩ g
  have := congrFun₂ ((isLift_pt f).mul_y g h) i i
  rw [t, Tor.zero_diag] at this
  rw [map_mul]; exact this

section
variable (c : IsChain b (pt z)) (l : ∀ v ∈ S.primes, Deep v → v ∈ T.primes)
include c l
theorem IsChain.has (i) : T.Has (chars z i) ∧ ∀ g, (chars z i g).1 - 1 ∈ maximalIdeal _ := by
  let _ := z.toAlgebra
  let q := Ideal.Quotient.mk (RingHom.ker z)
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  refine ⟨fun g m => Units.ext (Tor.kill q le_rfl ((Units.coeHom _).comp (chars z i)) (Matrix.entryLinearMap _ _ i i) (fun g => (coe_chars c.t i g).symm)
    (fun w a g m => (coe_chars c.t i g).trans (z.kerLift_injective ?_)) m), fun g => ?_⟩
  · exact (congrFun₂ (congrArg El.y ((isFlagged_of_unramified z c.unr l).unr g ⟨w, a, m⟩)) i i).trans (by simp)
  · simpa [coe_chars c.t, GPt.coord, Frame.o, GPt.χ] using ((isLocLift_universalLift n b S).map q).mem (.y g i i)
theorem IsChain.small : Pt.Small p (T.sum (chars z)) := Tor.small_sum (fun i => (c.has l i).1) fun i => (c.has l i).2
theorem IsChain.under {x : Pt O (T.Tor (n + 1)) k} (e : x.zp = sumPt z T) : Under z x ∧ ∀ i, ∀ v ∈ T.primes, ∀ g ∈ Dec v,
    x.chr (T.emb i (T.loc v.place g)) = (pt z).χ i g := by
  let _ := z.toAlgebra
  have K i v (m : v ∈ T.primes) g (a : g ∈ Dec v) : x.chr (T.emb i (T.loc v.place g)) = (pt z).χ i g := by
    rw [← x.character_padicIntPoint, e, sumPt, Pt.coe_chr_map, Pt.chr_ofChr _ (c.small l), T.sum_emb, T.artin_loc (T.mem_primes.1 m) g a, T.desc_toCl (c.has l i).1, coe_chars c.t]; rfl
  refine ⟨⟨fun v m => ⟨fun _ g a i => ?_, fun g a => ?_⟩, (Submodule.fg_range (Algebra.linearMap (𝒴 n b S) k)).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun μ => ?_))⟩, K⟩
  · have u := (isLift_pt z).uni v
    simp [K i v m g a, GPt.δ, GPt.loc, unipotentConj, c.t, Tor.zero_diag, u.2, (u.uinv 0).1.2, GPt.χ]
  · rw [Matrix.charpoly_of_upperTriangular]
    · simp [K _ v m g a, GPt.mat, toMat_apply, GPt.χ]
    · intro i j (h : j < i)
      have : wt (0 : Fin n → k) i j = 0 := Finset.prod_eq_zero (Finset.mem_univ (⟨j.1, by omega⟩ : Fin n)) (if_pos ⟨le_rfl, h⟩)
      simp [GPt.mat, toMat_apply, c.t, this]
  · rw [e]; exact (Ideal.Quotient.mk_surjective (Pt.ofChr (algebraMap ℤ_[p] _) (T.sum (chars z)) μ)).imp fun _ => congrArg z.kerLift
theorem IsChain.ratios (u : T.HasSplitArtinAndInjectiveUnits) {x : Pt O (T.Tor (n + 1)) k} (e : x.zp = sumPt z T) :
    T.eis O _ ≤ RingHom.ker x ∧ T.ratios (RingHom.ker x) = characterRatioPrime z T := by
  obtain ⟨r, -⟩ := T.ratios_sum u (algebraMap ℤ_[p] (𝒴 n b S ⧸ RingHom.ker z)) (fun i => (c.has l i).1) (fun i => (c.has l i).2) ⊥
  refine ⟨sup_le (by simp [Ideal.span_le, c.char]) (iSup_le fun i => Ideal.span_le.2 ?_), .trans ?_ (r.trans ?_)⟩
  · rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
    have m : T.art a = 1 := m
    rw [SetLike.mem_coe, RingHom.sub_mem_ker_iff, ← x.coe_chr, ← x.character_padicIntPoint, e, sumPt, Pt.coe_chr_map, Pt.chr_ofChr _ (c.small l), T.sum_emb, m]; simp
  · ext i j μ
    change (x.pull (T.glob i / T.glob j)).zp μ = 0 ↔ ((Pt.ofChr (algebraMap ℤ_[p] _) (T.sum (chars z))).pull (T.glob i / T.glob j)).zp μ = 0
    rw [Pt.zp_pull_comm, e, Pt.zp_eq_self_of_padicInt]; exact map_eq_zero_iff _ z.kerLift_injective
  · unfold characterRatioPrime; rw [padicIntHom_unique (algebraMap ℤ_[p] (𝒴 n b S ⧸ RingHom.ker z))]; rfl
theorem IsChain.spots_eq [IsCNL A] [PComplete p A] (s : 𝒴 n b S →+* A) [IsLocalHom s] (j : A →+* k) (e : j.comp s = z) (χ : Fin (n + 1) → F.G →* Aˣ)
    (has : ∀ i, T.Has (χ i)) (h : ∀ i g, χ i g = (pt s).χ i g) :
    characterRatioPrime z T = T.characterRatioIdeals χ (RingHom.ker j) ∧ sumPt z T = (Pt.ofChr (padicIntHom p A) (T.sum χ)).map j := by
  have sm i g : (χ i g).1 - 1 ∈ maximalIdeal A := by simpa [h, pt, GPt.coord, Frame.o, GPt.χ] using ((isLocLift_universalLift n b S).map s).mem (.y g i i)
  have K {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {α : Γ →* (𝒴 n b S ⧸ RingHom.ker z)ˣ} {β : Γ →* Aˣ} (a : Pt.Small p α) (c : Pt.Small p β)
      (q : ∀ g, Units.map z.kerLift.toMonoidHom (α g) = Units.map j.toMonoidHom (β g)) : (Pt.ofChr (algebraMap ℤ_[p] _) α).map z.kerLift = (Pt.ofChr (padicIntHom p A) β).map j := by
    let π := Ideal.Quotient.mk (RingHom.ker j)
    let u := Ideal.quotientMap (I := RingHom.ker z) (RingHom.ker j) s fun x m => (RingHom.congr_fun e x).trans m
    have r : z.kerLift = j.kerLift.comp u := Ideal.Quotient.ringHom_ext e.symm
    rw [r] at q ⊢
    have d : Pt.Small p ((Units.map π.toMonoidHom).comp β) := c.elim fun J ⟨co, m, h⟩ =>
      ⟨J.map π, (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite ..), Ideal.mem_map_of_mem π m, fun g => Ideal.mem_map_of_mem π (h g)⟩
    have q : (Units.map u.toMonoidHom).comp α = (Units.map π.toMonoidHom).comp β := MonoidHom.ext fun g => Units.ext (j.kerLift_injective (congrArg Units.val (q g)))
    have := d.pComplete
    have : (Pt.ofChr (algebraMap ℤ_[p] _) α).map u = (Pt.ofChr (padicIntHom p A) β).map π := by
      rw [Pt.ofChr_map _ _ c d, Pt.ofChr_map (g := u) _ a (q ▸ d), q, padicIntHom_unique (u.comp _), padicIntHom_unique (π.comp _)]
    exact RingHom.ext fun μ => congrArg j.kerLift (RingHom.congr_fun this μ)
  have q i g : Units.map z.kerLift.toMonoidHom (chars z i g) = Units.map j.toMonoidHom (χ i g) := Units.ext (by
    rw [Units.coe_map, Units.coe_map, h, coe_chars c.t]; exact (RingHom.congr_fun e _).symm)
  have has' i := (c.has l i).1
  have su : Surjective T.toCl := toCl_surjective _ _
  refine ⟨funext₂ fun i m => Ideal.ext fun μ => ?_, K (c.small l) (Tor.small_sum has sm) fun t => ?_⟩
  · obtain ⟨a, x⟩ := Tor.small_div has' (fun i => (c.has l i).2) i m
    obtain ⟨d, y⟩ := Tor.small_div has sm i m
    exact (map_eq_zero_iff _ z.kerLift_injective).symm.trans (RingHom.congr_fun (K x y (su.forall.2 fun g => by
      simp only [T.desc_toCl a, T.desc_toCl d, MonoidHom.div_apply, map_div, q])) μ).congr_left
  · simp only [Fld.Lev.Sd.sum_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨g, e⟩ := su (T.art (t i))
    rw [← e, T.desc_toCl (has i), T.desc_toCl (has' i), q]
end

theorem Under.map (h : Under f x) (g : R →+* R') : Under (g.comp f) (x.map g) := by
  refine ⟨fun v m => have c := (h.1 v m).ch.map g; ⟨c.wild, c.roots⟩, ?_⟩
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have := h.2.map (AlgHom.toLinearMap (⟨g, fun _ => rfl⟩ : R →ₐ[𝒴 n b S] R'))
  rwa [Submodule.map_span, ← Set.range_comp] at this
theorem under_low (l : S ≤ S₀) : Under (f.comp (low n b l)) x ↔ Under f x := by
  let _ := f.toAlgebra
  let _ := (f.comp (low n b l)).toAlgebra
  let _ := (low n b l).toAlgebra
  have : IsScalarTower (𝒴 n b S₀) (𝒴 n b S) R := .of_algebraMap_eq' rfl
  have e := Submodule.restrictScalars_span (𝒴 n b S₀) (𝒴 n b S) (low_surjective l) (.range x.zp)
  exact ⟨fun h => ⟨by simpa using h.1, .of_restrictScalars (𝒴 n b S₀) (e ▸ h.2)⟩,
    fun h => ⟨by simpa using h.1, e ▸ h.2.restrictScalars_of_surjective (low_surjective l)⟩⟩
theorem exists_under (δ : T.Tor (n + 1) →* Rˣ) (h : ∀ v ∈ T.primes, CharsAt (pt f) δ v) (reg : ∀ v ∈ T.primes, ¬ Wild v → Regular (pt f) v) :
    ∃ x : Pt ℤ_[p] (T.Tor (n + 1)) R, Under f x ∧ x.chr = δ := by
  let _ := f.toAlgebra
  choose L e using fun v : T.primes => (h v v.2).ch.linear (reg v v.2)
  choose L' e' using fun v i => Tor.exists_linear f (L v i)
  have fg := Tor.adjoin_fg (𝒴 n b S) (s := {x | x ∈ ⨆ v, ⨆ i, (L' v i).range ∧ IsIntegral (𝒴 n b S) x})
    (Submodule.fg_iSup _ fun v => Submodule.fg_iSup _ fun i => Submodule.fg_range (L' v i)) fun _ => id
  obtain ⟨x, rfl, fg⟩ := Tor.exists_fin (p := p) _ δ _ fg (Tor.mem_of_loc ((Algebra.adjoin (𝒴 n b S) _).toSubmonoid.comap ((Units.coeHom R).comp δ)) fun v m g a i =>
    Algebra.subset_adjoin ⟨Submodule.mem_iSup_of_mem ⟨v, m⟩ (Submodule.mem_iSup_of_mem i ⟨_, (e' _ _ g).trans (e ⟨v, m⟩ i g a)⟩),
      ((pt (.id (𝒴 n b S))).mat g).charpoly, Matrix.charpoly_monic _, by
        rw [← Polynomial.eval_map, ← Matrix.charpoly_map, ← Tor.mat_comp]; exact (h v m).ch.root a i⟩)
  exact ⟨x, ⟨h, by rwa [Pt.zp_eq_self_of_padicInt]⟩, rfl⟩
theorem Under.zp_eq_of_chr_eq (h : Under f x) (h' : Under f x') (e : x.chr = x'.chr) : x.zp = x'.zp := letI := f.toAlgebra; Tor.ext_fin (𝒴 n b S) h.2 h'.2 (by simpa using e)

theorem Under.existsUnique {O : Type} [CommRing O] [IsCoef p O] [IsCNL R] [CharP k p] {r : R →+* k} (su : Surjective r) {x₀ : Pt O (T.Tor (n + 1)) k}
    (h : Under (r.comp f) x₀) (reg : ∀ v ∈ T.primes, ¬ Wild v → Regular (pt (r.comp f)) v) : ∃! x, Under f x ∧ x.map r = x₀ := by
  have := IsLocalHom.of_surjective r su
  have : IsAdicComplete (RingHom.ker r) R := by rw [ker_eq_maximalIdeal r su]; infer_instance
  choose! rg ψ c red using fun v m => (h.1 v m).ch.exists_lift su (CharP.cast_eq_zero k p) (reg v m)
  obtain ⟨δ, e⟩ := Tor.exists_val c rg
  obtain ⟨y, u, rfl⟩ := exists_under (f := f) δ (fun v m => ⟨fun w g a i => (e v m g a i).trans ((c v m).wild w g a i),
    fun g a => by simp only [e v m g a, (c v m).roots g a]⟩) rg
  have q : x₀.chr = (y.map r).chr := Tor.val_ext fun v m g a i => (red v m g a i).trans (congrArg r (e v m g a i)).symm
  obtain ⟨x : Pt O _ R, ⟨a, rfl : x.map r = x₀⟩, -⟩ := (Tor.patch (p := p) (O := O)).lift r su (by simp) ((Units.coeHom R).comp y.chr) x₀ fun g => congrArg Units.val (DFunLike.congr_fun q g)
  have a : x.chr = y.chr := MonoidHom.ext fun g => Units.ext (a g)
  have zp : x.zp = y.zp := Tor.eq_of_chr_eq_of_sub_mem (RingHom.ker r) (by simp) (fun μ => (RingHom.sub_mem_ker_iff r).2 (RingHom.congr_fun (letI := (r.comp f).toAlgebra; Tor.ext_fin (𝒴 n b S) h.2 (u.map r).2 (by simpa using q)) μ)) (by simpa using a)
  have u : Under f x := ⟨a ▸ u.1, zp ▸ u.2⟩
  exact ⟨x, ⟨u, rfl⟩, fun x' ⟨u', e⟩ => Pt.ext_of_sub_mem (RingHom.ker r) (by simp) (fun μ => (RingHom.sub_mem_ker_iff r).2 (RingHom.congr_fun e μ))
    (Tor.val_ext fun v m g a => congrFun ((u'.1 v m).ch.unique (u.1 v m).ch (rg v m) r (fun _ _ => RingHom.congr_fun e _) a))⟩
theorem Under.regular [IsCNL R] [CharP k p] {r : R →+* k} (su : Surjective r) {x₀ : Pt O (T.Tor (n + 1)) k} (h : Under (r.comp f) x₀)
    {v} (m : v ∈ T.primes) (w : ¬ Wild v) (reg : Regular (pt (r.comp f)) v) : Regular (pt f) v :=
  ((h.1 v m).ch.exists_lift su (CharP.cast_eq_zero k p) fun _ => reg).1 w
theorem Under.exists_idem [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R) (h : Under f x) {v} (m : v ∈ T.primes) (w : ¬ Wild v) (reg : Regular (pt f) v) :
    ∃ e : Fin (n + 1) → Ot (pt f).t, CompleteOrthogonalIdempotents e ∧
      ∀ g ∈ Dec v, Ot.of (pt f).t ((pt f).x g).y = ∑ i, (x.chr (T.emb i (T.loc v.place g))).1 • e i := by
  have c := (h.1 v m).ch
  obtain ⟨g, a, s⟩ := reg
  have s := Tor.sep_of (c.roots g a ▸ s)
  obtain ⟨ψ, Φ, c', e, H⟩ := (c.map (residue R)).exists_diag ((residue_eq_zero_iff _).2 hp) w a s (c.roots g a)
  refine ⟨_, (CompleteOrthogonalIdempotents.single fun _ => R).map Φ.toRingHom, fun h d => (H h d).symm.trans ?_⟩
  rw [← c.ext c' a s e.symm d, pi_eq_sum_univ' (Tor.val _ v h)]; simp only [map_sum, map_smul]; rfl
theorem Under.res {F' : Fld E} {b' : Base F'} {S' : F'.Lev} {l : F' ≤ F} {f' : 𝒴 n b' S' →+* R} (h : Under f x) (r : IsRestr l b b' (pt f) (pt f'))
    (le : f'.range ≤ f.range) (reg : ∀ v ∈ (T.above l).primes, ¬ Wild v → Regular (pt f') v) : Under f' (x.pull ((T.above l).toTor T _ l)) := by
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  have c v (m : v ∈ (T.above l).primes) : CharsAt (pt f') (x.pull ((T.above l).toTor T _ l)).chr v := by
    have m := (T.above l).mem_primes.1 m
    have c := h.1 (F.prime v.place) (Univ.prime_mem.2 m)
    obtain ⟨a, ha⟩ : ∃ a : F.G, a.1 • v.place = (F.prime v.place).place := ⟨⟨_, F.mover_mem _⟩, F.mover_smul _⟩
    have d g (d : g ∈ Dec v) : a * Fld.res l g * a⁻¹ ∈ Dec (F.prime v.place) := show a.1 * g * a.1⁻¹ ∈ (F.prime v.place).place.D by
      rw [← ha, Place.mem_D_smul]; simpa [mul_assoc] using show g.1 ∈ v.place.D from d
    have e g (d : g ∈ Dec v) i : (x.pull ((T.above l).toTor T _ l)).chr ((T.above l).emb i ((T.above l).loc v.place g)) =
        x.chr (T.emb i (T.loc (F.prime v.place).place (a * Fld.res l g * a⁻¹).1)) := by
      rw [Pt.chr_pull, Fld.Lev.toTor, Fld.Lev.torMap_emb, Fld.Lev.levelNormHom_loc (hw := m) (ha := g.2), ← ha, ← T.loc_smul (hg := a.2)]
      all_goals first | exact ⟨d, l g.2⟩ | exact d | rfl
    have y g : Tor.mat f' g = Tor.mat f (Fld.res l g) := congrArg₂ toMat r.t (r.y g)
    refine ⟨fun w g m i => ?_, fun g m => ?_⟩
    swap
    · simp only [e g m, ← c.roots _ (d g m), ← Tor.mat_apply]
      rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, y]
    have w' : Wild (F.prime v.place) := (place_mem (S := wildLev F)).2 w
    have s : up v = up (F.prime v.place) := by
      simp only [up, decide_eq_decide]; rw [← ha]; exact ((E.isPrimeSet_P (K := F.G) F.le).stable.smul_mem_iff a.2).symm
    obtain ⟨β, t, k⟩ := (r.k v w).2 a⁻¹ (by rw [← ha]; exact inv_smul_smul a.1 _)
    obtain ⟨u, hu, U⟩ := Tor.exists_flag f (F.prime v.place)
    obtain ⟨u', hu', U'⟩ : ∃ u : (Ot (pt f).t)ˣ, u.1 = Ot.of _ ((pt f').k v) ∧ ∀ g, Ot.of (pt f).t ((pt f').loc v g).y = u⁻¹.1 * Ot.of (pt f).t ((pt f').x g).y * u.1 := by
      rw [← r.t]; exact Tor.exists_flag f' v
    have k : Ot.of (pt f).t β = u'⁻¹.1 * (Tor.rep f a⁻¹ * u) := by rw [Units.eq_inv_mul_iff_mul_eq, hu, hu']; exact k.symm
    have y : Ot.of (pt f).t ((pt f').x g).y = Tor.rep f (Fld.res l g) := r.y g
    have o z : Tor.rep f a⁻¹ * (Tor.rep f a * z) = z := ((Tor.rep f).toHomUnits a).inv_mul_cancel_left z
    have q : triangularAlgebraMul (pt f).t β ((pt f).loc (F.prime v.place) (a * Fld.res l g * a⁻¹)).y = triangularAlgebraMul (pt f).t ((pt f').loc v g).y β :=
      (Ot.of (pt f).t).injective (by simp [k, U, U', y, mul_assoc, o])
    have q := congrFun₂ q i i
    rw [(triangularAlgebraMul_mem_triangular _ t ((isLift_pt f).tri _ w' _ (d g m))).2, (triangularAlgebraMul_mem_triangular _ (s ▸ (isLift_pt f').tri v w g m) t).2, mul_comm] at q
    have un : IsUnit (Ot.of (pt f).t β) := by simpa [k] using (Group.isUnit a⁻¹).map (Tor.rep f)
    rw [Ot.isUnit_iff, Matrix.det_eq_sign_charpoly_coeff, charpoly_tri _ t, IsUnit.mul_iff, Polynomial.coeff_zero_prod, IsUnit.prod_univ_iff] at un
    rw [e g m, c.wild w' _ (d g m)]
    exact IsUnit.mul_right_cancel (by simpa using un.2 i) q
  obtain ⟨y, u, e⟩ := exists_under _ c reg
  refine ⟨c, Tor.ext_fin (𝒴 n b S) (x := y.zp) (y := (x.pull ((T.above l).toTor T _ l)).zp) ?_ (h.2.of_le (Submodule.span_mono ?_)) (by simpa using e) ▸ u.2⟩
  · obtain ⟨s, e⟩ := u.2
    refine (Submodule.fg_span s.finite_toSet).of_le (Submodule.span_le.2 fun z m => ?_)
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (e.ge (Submodule.subset_span m))
    refine Submodule.sum_mem _ fun i m => ?_
    obtain ⟨a, e⟩ := le ⟨c i, rfl⟩
    change f' (c i) * i ∈ _
    rw [← e]; exact Submodule.smul_mem _ a (Submodule.subset_span m)
  · rw [Pt.zp_pull_comm]; exact Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩

end ArtinAllFields.GaloisLifts.LiftingRing
