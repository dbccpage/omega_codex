import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.TraceLimits
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.ResiduallyTrivialModel
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Characters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.CompleteNoetherian
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}

namespace ArtinianPointMasses
variable {O B B' R R' Γ Δ : Type} [CommRing O] [IsCoef p O] [CommRing B] [CA.IsCNL B] [CommRing B'] [CA.IsCNL B'] [CommRing R] [CommRing R']
  [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ]
set_option linter.unusedSectionVars false

theorem exists_ev [PComplete p B] {W : Polynomial B} (mo : W.Monic) (d : W.map (residue B) = (Polynomial.X - 1) ^ W.natDegree) {g : B →+* R} {u}
    (z : W.eval₂ g u = 0) : ∃ ψ : Iwasawa B (Multiplicative ℤ_[p]) →+* R, (∀ b, ψ (algebraMap B _ b) = g b) ∧ ψ (of B (.ofAdd 1)) = u := by
  have rad : AdjoinRoot.root W - 1 ∈ ((maximalIdeal B).map (AdjoinRoot.of W)).radical := by
    let f : ResidueField B →+* _ := Ideal.quotientMap ((maximalIdeal B).map (AdjoinRoot.of W)) _ Ideal.le_comap_map
    have e := congrArg (Polynomial.eval₂ f (Ideal.Quotient.mk _ (AdjoinRoot.root W))) d
    rw [Polynomial.eval₂_map, show f.comp (residue B) = (Ideal.Quotient.mk _).comp (AdjoinRoot.of W) from rfl, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root,
      Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one] at e
    exact ⟨W.natDegree, Ideal.Quotient.eq_zero_iff_mem.1 e.symm⟩
  have := complete_of_le (complete_of_finite (I := maximalIdeal B) inferInstance (g := AdjoinRoot.of W) (RingHom.finite_algebraMap.2 mo.finite_adjoinRoot))
    (I := .span {AdjoinRoot.root W - 1}) (Submodule.fg_span_singleton _) ((Ideal.span_singleton_le_iff_mem _).2 rad)
  obtain ⟨f, hf⟩ := CA.exists_eval (R := B) (.span {AdjoinRoot.root W - 1}) (fun _ : Unit => AdjoinRoot.root W - 1) fun _ => Ideal.mem_span_singleton_self _
  let l : Multiplicative ℤ_[p] →ₜ* Multiplicative (Unit → ℤ_[p]) :=
    ⟨.mk' (fun a => .ofAdd fun _ => a.toAdd) fun _ _ => rfl, continuous_ofAdd.comp (continuous_pi fun _ => continuous_toAdd)⟩
  obtain ⟨s, hs⟩ : ∃ s : Iwasawa B (Multiplicative ℤ_[p]) →ₐ[B] MvPowerSeries Unit B, s (of B (.ofAdd 1)) = 1 + .X () :=
    ⟨(Iwasawa.coords B (ContinuousMulEquiv.refl _)).toAlgHom.comp (push B l), by
      rw [AlgHom.comp_apply, push_of]; exact coords_of_basis (A := B) (ContinuousMulEquiv.refl (Multiplicative (Unit → ℤ_[p]))) ()⟩
  exact ⟨(AdjoinRoot.lift g u z).comp (f.comp s).toRingHom, fun b => (congrArg (AdjoinRoot.lift g u z) ((f.comp s).commutes b)).trans (by simp), by simp [hs, hf]⟩

theorem local_pull (x : Pt O Γ B) [IsLocalHom x] [IsFiniteZpModule p Δ] (φ : Δ →ₜ* Γ) : IsLocalHom (x.pull φ) :=
  ⟨fun a h => (isLocalHom_push (A := O) φ).1 a (isUnit_of_map_unit x _ h)⟩

theorem local_germ (x : Pt O Γ B) [IsLocalHom x] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] : IsLocalHom (x.germ Δ) :=
  ⟨fun a h => (local_pull x (.fst Γ Δ)).1 a (by rw [← Pt.germ_aug]; exact h.map (aug B Δ))⟩

theorem along_fst (z : Pt O ((Γ × Δ) × Multiplicative ℤ_[p]) R) (c) : (z.along c).fst = z.fst.fst := by
  simp only [Pt.along, Pt.fst, Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun a => Prod.ext rfl (map_one c))

theorem along_snd [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] (y : Pt O (Γ × Δ) R) (c a) :
    (((y.germ (Multiplicative ℤ_[p])).along c).snd.chr a).1 = algebraMap R _ (y.snd.chr a).1 * of R (c a) := by
  simp only [Pt.along, Pt.chr_pull]
  exact y.germ_of _

theorem fin_fst [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] (x : Pt O Γ R) (U : OpenSubgroup Δ) : (x.fin U).fst = x.map (algebraMap R _) := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]

theorem fin_snd [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] (x : Pt O Γ R) (U : OpenSubgroup Δ) (a : Δ) : ((x.fin U).snd.chr a).1 = .single a 1 := by
  rw [Pt.chr_pull, Pt.coe_chr, Pt.fin, Pt.map_apply, Pt.germ_of]; simp

theorem fin_map [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] (x : Pt O Γ R) (U : OpenSubgroup Δ) (g : R →+* R') :
    (x.map g).fin U = (x.fin U).map (MonoidAlgebra.mapRingHom _ g) := by
  rw [Pt.fin, Pt.germ_map]; rfl

theorem psum_map [Nontrivial R'] {W : Polynomial R} (mo : W.Monic) (g : R →+* R') (j) : psum j (W.map g) = g (psum j W) := by
  simp only [psum, Polynomial.reverse, mo.natDegree_map, Polynomial.reflect_map]
  generalize W.reflect _ = V
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [newton]
    | succ k => rw [newton, newton]; simp [fun i : Fin k => ih (i + 1) (by omega)]

variable {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {Ξ : S.BoundedMeasures 𝔰} {Q : GPt F n R} {ι : B →+* R} {σ : MatRep F.G (Fin (n + 1)) B}
  {x : Pt O (S.Tor (n + 1)) R}

theorem exists_rep [Algebra B R] (hp : (p : B) ∈ maximalIdeal B) (h : IsFlagged S B Q) : ∃ ρ : MatRep F.G (Fin (n + 1)) R, ρ.IsRep B S.set ∧ ∀ g, ρ g = Q.mat g :=
  have one g (e : Q.x g = 1) : Q.mat g = 1 := by rw [GPt.mat, e]; exact toMat_one _
  ⟨⟨⟨Q.mat, one _ h.one⟩, fun a b => show toMat Q.t (Q.x (a * b)).y = _ by rw [h.mul]; exact toMat_orderMul Q.t (Q.x a).y (Q.x b).y⟩,
    ⟨hp, fun i k => (IsCont.const (wt Q.t i k)).mul (h.cont_y i k), fun g m => one g (h.unr g m)⟩, fun _ => rfl⟩

variable (S Q ι σ) in
structure IsMod : Prop where
  rep : σ.IsRep B S.set
  triv : ∀ g i k, (σ g - 1) i k ∈ maximalIdeal B
  sim : ∃ D : (Mat n R)ˣ, ∀ g, (σ g).map ι = D.1 * Q.mat g * D⁻¹.1
  flag : letI := ι.toAlgebra; IsFlagged S B Q

theorem IsMod.map (h : IsMod S Q ι σ) (φ : B →+* B') [IsLocalHom φ] (f : R →+* R') (ι' : B' →+* R') (e : ∀ b, ι' (φ b) = f (ι b)) :
    IsMod S (Q.map f) ι' (σ.map φ) := by
  let _ := ι.toAlgebra
  let _ := ι'.toAlgebra
  obtain ⟨D, hD⟩ := h.sim
  refine ⟨h.rep.localHom φ, fun g i k => ?_, ⟨D.map f.mapMatrix.toMonoidHom, fun g => ?_⟩, h.flag.map φ (IsCont.jacobson_le φ) f fun b => (e b).symm⟩
  · rw [show σ.map φ g - 1 = φ.mapMatrix (σ g - 1) by rw [map_sub, map_one]; rfl]
    exact map_nonunit φ _ (h.triv g i k)
  · rw [show (σ.map φ g).map ι' = ((σ g).map ι).map f from Matrix.ext fun _ _ => e _, hD, Matrix.map_mul, Matrix.map_mul, GPt.mat_map]; rfl

variable (σ) in
def tw (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) B) : MatRep F.G (Fin (n + 1)) B := σ.twist (y.snd.chr.comp S.toCl.toMonoidHom)

variable (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) B)

theorem tw_apply (g) : tw σ y g = (y.snd.chr (S.toCl g)).1 • σ g := rfl

variable [IsLocalHom y]

theorem isRep_twist [Algebra B R] {ρ : MatRep F.G (Fin (n + 1)) R} (h : ρ.IsRep B S.set) :
    (ρ.twist ((y.map (algebraMap B R)).snd.chr.comp S.toCl.toMonoidHom)).IsRep B S.set := by
  have := local_pull y (.inr _ _)
  refine h.twist ((((Lo.isCont_of (O := O) (G := S.LevelClassGroup)).comp S.toCl.continuous).localHom y.snd).algebraMap R) ?_
  rintro g ⟨w, hw, m⟩
  exact (congrArg (y.map (algebraMap B R)).snd.chr (toCl_pKer (inertia_le_pKer hw ⟨m, g.2⟩))).trans (map_one _)

theorem IsMod.triv_tw (M : IsMod S Q ι σ) (g i k) : (tw σ y g - 1) i k ∈ maximalIdeal B := by
  have := local_pull y (.inr _ _)
  convert add_mem (Ideal.mul_mem_right (σ g i k) _ (map_nonunit y.snd _ (Lo.of_sub_one (S.toCl g)))) (M.triv g i k) using 1
  rw [tw_apply, Pt.coe_chr, map_sub, map_one]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

variable (Th 𝔰 Q x) in
def Good [IsLocalRing R] : Prop := Th.IsPointOfSheet x ∧ x.centre ≤ 𝔰 ∧ Q.Above x

theorem Good.map [IsLocalRing R] [IsArtinianRing R] [IsLocalRing R'] [IsArtinianRing R'] (P : Th.ComplexesTheorems) (L : S.Large) (h : Good Th 𝔰 Q x) (f : R →+* R') :
    Good Th 𝔰 (Q.map f) (x.map f) := by
  have nu r (m : ¬ IsUnit r) : ¬ IsUnit (f r) := ((ResiduallyTrivialModel.nil_of_mem m).map f).not_isUnit
  have : IsLocalHom f := ⟨fun r => not_imp_not.1 (nu r)⟩
  obtain ⟨on, le, a⟩ := h
  refine ⟨P.on_map L on (.of_complete (by rw [Pt.centre_map]; exact on.near.seed)), (x.centre_map_le f).trans le, fun j => nu _ (a.t_mem j), ?_,
    fun v w g m i => by rw [GPt.δ_map, a.wild v w g m i]; rfl, fun v m w => ?_, fun g i => by simpa only [map_sub, GPt.χ_map, Pt.coe_chr_map] using nu _ (a.diag g i)⟩
  · have key (z : Mat n R) (m : z ∈ Submodule.span R (Set.range fun g => (Q.x g).y)) : z.map f ∈ Submodule.span R' (Set.range fun g => ((Q.map f).x g).y) := by
      induction m using Submodule.span_induction with
      | mem _ m => obtain ⟨g, rfl⟩ := m; exact Submodule.subset_span ⟨g, rfl⟩
      | zero => simp
      | add _ _ _ _ h k => rw [Matrix.map_add _ f.map_add]; exact add_mem h k
      | smul r _ _ h => rw [Matrix.map_smul' _ _ _ f.map_mul]; exact Submodule.smul_mem _ _ h
    refine Submodule.eq_top_iff'.2 fun z => ?_
    rw [Matrix.matrix_eq_sum_single z]
    exact sum_mem fun i _ => sum_mem fun k _ => by simpa using Submodule.smul_mem _ (z i k) (key (.single i k 1) (a.span.ge trivial))
  · obtain ⟨k, u, h⟩ := a.tame v m w
    refine ⟨k.map f, ⟨fun i l c => (congrArg f (u.1 i l c)).trans f.map_zero, fun i => by simp [u.2]⟩, fun g d => ?_⟩
    rw [show unipotentConj (Q.map f).t (k.map f) ((Q.map f).x g) = (unipotentConj Q.t k (Q.x g)).map f from (map_uconj ..).symm]
    exact ⟨fun i l c => (congrArg f ((h g d).1 i l c)).trans f.map_zero, fun i => congrArg f ((h g d).2 i)⟩

theorem Good.nil [IsLocalRing R] [IsArtinianRing R] (h : Good Th 𝔰 Q x) (f : R →+* R') : IsNilpotent ((S.eis O _).map (x.map f)) := by
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have : (S.eis O _).map x ^ k = ⊥ := le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 h.1.near.seed.eis_le) k).trans e.le)
  exact ⟨k, by rw [Pt.map, ← Ideal.map_map, ← Ideal.map_pow, this, Ideal.map_bot]; rfl⟩

theorem Good.over [IsLocalRing R] [IsArtinianRing R] (h : Good Th 𝔰 Q x) (f : R →+* R') : S.Over 𝔰 (x.map f) :=
  ⟨complete_of_nilpotent (h.nil f), fun a m => ((h.1.near.over h.2.1).2 a m).map f⟩

theorem IsMod.spec [IsLocalRing R] [IsArtinianRing R] (M : IsMod S Q ι σ) (h : IsSelmer Th Ξ) (G : Good Th 𝔰 Q (y.fst.map ι)) :
    Ideal.span {Ξ.val S (y.map ι)} = ((tw σ y).selmerDetIdeal B S.set (S.set \ E.P)).map ι := by
  let _ := ι.toAlgebra
  obtain ⟨ρ, hρ, e⟩ := exists_rep M.rep.p_mem M.flag
  obtain ⟨D, hD⟩ := M.sim
  have hZ := IsBalanced.xi F.le S.isLevel
  have r : (tw σ y).IsRep B S.set := isRep_twist y M.rep
  refine (h.spec S ⟨le_rfl, fun _ a b => (b a).elim⟩ B (y.map ι) Q G.1 G.2.1 ⟨y, ‹_›, fun μ => ?_⟩ M.flag G.2.2 _ fun g => ?_).trans
    ((ArtinSoluble.Selmer.selIdeal_congr F.odd hZ (isRep_twist y hρ) (r.base R) fun g => ?_).trans (r.selmerDetIdeal_base R hZ))
  · change ¬ IsUnit (ι (y μ) - ι (y μ)); simp
  · rw [← e]; rfl
  · change (ι (y.snd.chr (S.toCl g)).1 • ρ g).charpoly = (((y.snd.chr (S.toCl g)).1 • σ g).map ι).charpoly
    rw [Matrix.map_smul' _ _ _ ι.map_mul, hD, ← smul_mul_assoc, Matrix.charpoly_mul_comm, mul_smul_comm, Units.inv_mul_cancel_left, e]

theorem IsMod.weier {R₀ : Type} [CommRing R₀] [IsLocalRing R₀] [IsArtinianRing R₀] [IsArtinianRing R] {Q : GPt F n R₀} {x} {f : R₀ →+* R}
    (M : IsMod S (Q.map f) ι σ) (P : Th.ComplexesTheorems) (h : IsSelmer Th Ξ) (G : Good Th 𝔰 Q x) (e : (y.map ι).fst = x.map f) {c} (hc : S.IsAxis c) :
    ∃ W : Polynomial B, W.Monic ∧ Ξ.weier c (y.map ι) = W.map ι ∧
      ∀ j k : ℕ, ∃ t ∈ AddSubgroup.closure (Set.range fun g => (tw σ y g).trace), psum j W - t ∈ maximalIdeal B ^ k := by
  have le : S.DeepLE S := ⟨le_rfl, fun _ a b => (b a).elim⟩
  have : PComplete p B := .of_mem (maximalIdeal B) M.rep.p_mem
  have : CA.IsCNL (Iwasawa B (Multiplicative ℤ_[p])) := {}
  have := local_germ (Δ := Multiplicative ℤ_[p]) y
  have : IsLocalHom ((y.germ (Multiplicative ℤ_[p])).along c) := local_pull _ _
  obtain ⟨W, mo, dist, sel, lim⟩ := exists_weier (ρ := tw σ y) (isRep_twist y M.rep) (M.triv_tw y) hc
    (τ := tw (σ.map (algebraMap B _)) ((y.germ (Multiplicative ℤ_[p])).along c)) fun g i k => by
      simp only [tw_apply, along_snd, Matrix.smul_apply, MatRep.map_apply, Matrix.map_apply, smul_eq_mul, map_mul]; ring
  have ov : S.Over 𝔰 (y.map ι).fst := by rw [e]; exact G.over f
  have key (R' : Type) [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') u (V : Polynomial B) (m : V.Monic)
      (d : V.map (residue B) = (Polynomial.X - 1) ^ V.natDegree) (z : (V.map ι).eval₂ g u = 0) : (Ξ.weier c (y.map ι)).eval₂ g u = 0 ↔ (W.map ι).eval₂ g u = 0 := by
    rw [Polynomial.eval₂_map] at z ⊢
    obtain ⟨ψ, a, b⟩ := exists_ev (p := p) m d z
    have a' : ψ.comp (algebraMap B _) = g.comp ι := RingHom.ext a
    have e₁ : ((y.germ _).map ψ).fst = (y.map ι).map g := by rw [Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map, a']; rfl
    have e₂ : ((y.map ι).map g).fst = x.map (g.comp f) := congrArg (Pt.map · g) e
    have e₃ : (((y.germ _).map ψ).snd.chr (.ofAdd 1)).1 = u := by rw [Pt.chr_pull, Pt.coe_chr, Pt.map_apply, Pt.germ_of]; simpa using b
    have ov' : S.Over 𝔰 ((y.map ι).map g).fst := by rw [e₂]; exact G.over _
    have as := weier_associated h.reduces le hc (z := (y.germ _).map ψ) (by rwa [e₁])
    rw [e₁, e₃, weier_map h.reduces le hc ov g ov', Polynomial.eval_map] at as
    have sp := (M.map (algebraMap B _) g ψ a).spec ((y.germ (Multiplicative ℤ_[p])).along c) h (by
      rw [along_fst]
      change Good Th 𝔰 _ ((y.germ _).map ψ).fst.fst
      rw [e₁, e₂]; exact G.map P h.seed.large (g.comp f))
    rw [sel, Ideal.map_span, Set.image_singleton, Polynomial.aeval_def, Polynomial.hom_eval₂, a', b] at sp
    rw [← as.eq_zero_iff, ← Ideal.span_singleton_eq_bot, ← Ideal.span_singleton_eq_bot, ← sp]; rfl
  have mo' := ((isWeier_iff h.reduces le hc ov).2 rfl).monic
  have d₁ := ResiduallyTrivialModel.dvd_of_roots (mo.map ι) fun R' _ _ _ g u z => (key R' g u W mo dist z).2 z
  have d₂ : _ ∣ W.map ι := ResiduallyTrivialModel.dvd_of_roots mo' fun R' _ _ _ g u z => by
    obtain ⟨V, m, d, r⟩ := weier_reduce O n le hc
    replace r := r h.reduces _ ov
    obtain ⟨k, hk⟩ : IsNilpotent (((V.map y).map ι).eval₂ g u) := by
      have : IsNilpotent (Ξ.weier c (y.map ι) - (V.map y).map ι) := Polynomial.isNilpotent_iff.2 fun i => (G.nil f).imp fun k z => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
        rw [← e] at z
        exact Ideal.mem_bot.1 (z.le (Ideal.pow_mem_pow (r i) k))
      simpa [z] using this.map (Polynomial.eval₂RingHom g u)
    refine (key R' g u (V.map y ^ k) ((m.map y).pow k) ?_ (by rwa [Polynomial.map_pow, Polynomial.eval₂_pow])).1 z
    have : ((V - (Polynomial.X - 1) ^ V.natDegree).map y).map (residue B) = 0 := Polynomial.ext fun i => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact (residue_eq_zero_iff _).2 (map_nonunit y _ (d i))
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, sub_eq_zero] at this
    rw [Polynomial.map_pow, this, (m.map y).natDegree_pow, m.natDegree_map, pow_mul']
  exact ⟨W, mo, (le_total _ _).elim (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (mo.map ι) mo' d₁)
    fun l => (Polynomial.eq_of_monic_of_dvd_of_natDegree_le mo' (mo.map ι) d₂ l).symm, lim⟩

theorem exists_pow [Algebra B B'] [Module.Finite B B'] {V : Type} [AddCommGroup V] [Module B V] (l : B' →ₗ[B] V) (k : ℕ) :
    ∃ m : ℕ, ∀ b ∈ maximalIdeal B' ^ m, l b ∈ maximalIdeal B ^ k • LinearMap.range l := by
  obtain ⟨m, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (CA.radical_map_maximalIdeal (f := algebraMap B B') (RingHom.finite_algebraMap.2 ‹_›).to_isIntegral).ge
    (IsNoetherian.noetherian _)
  refine ⟨m * k, fun b h => IsCont.map_mem_smul l (N := ⊤) (fun x _ => LinearMap.mem_range_self l x) ?_⟩
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  exact Ideal.pow_right_mono le k (by rwa [← pow_mul])

theorem IsMod.limit [IsLocalRing R] [IsArtinianRing R] (M : IsMod S Q ι σ) (P : Th.ComplexesTheorems) (h : IsSelmer Th Ξ) (x : Pt O (S.Tor (n + 1)) B) [IsLocalHom x]
    (G : Good Th 𝔰 Q (x.map ι)) {γ f} (hγ : Axis S γ) (hf : IsTestFn S f) (j) : ∃ b, mass S γ j f Ξ (x.map ι) = ι b ∧
      ∀ k : ℕ, ∃ t, ι t ∈ AddSubgroup.closure (Set.range fun g => (Q.mat g).trace) ∧ b - t ∈ maximalIdeal B ^ k := by
  classical
  obtain ⟨c, hc⟩ := hγ
  obtain ⟨U, hU⟩ := hf
  let _ := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  have : PComplete p B := .of_mem (maximalIdeal B) M.rep.p_mem
  have := CA.isCNL_of_surjective_of_nontrivial (proj (A := B) U).toRingHom (proj_surjective U)
  have := IsLocalHom.of_surjective (proj (A := B) U).toRingHom (proj_surjective U)
  have := local_germ (Δ := S.LevelClassGroup) x
  have : IsLocalHom (x.fin U) := RingHom.isLocalHom_comp _ _
  have : IsLocalHom (algebraMap B (MonoidAlgebra B (S.LevelClassGroup ⧸ U.toSubgroup))) := ⟨fun a u => by
    have := u.map (MonoidAlgebra.lift B B _ 1); rwa [AlgHom.commutes] at this⟩
  have : IsArtinianRing (MonoidAlgebra R (S.LevelClassGroup ⧸ U.toSubgroup)) := .of_finite R _
  obtain ⟨W, mo, e, lim⟩ := (M.map (algebraMap B _) (algebraMap R _) (MonoidAlgebra.mapRingHom (S.LevelClassGroup ⧸ U.toSubgroup) ι) (by simp)).weier (x.fin U) P h G
    (by rw [← fin_map, fin_fst]) hc.axis
  rw [mass_eq h.reduces ⟨le_rfl, fun _ a b => (b a).elim⟩ (G.1.near.over G.2.1) hc hU, fin_map, e, psum_map mo, Finsupp.sum_fintype _ _ fun _ => smul_zero _]
  obtain ⟨l, hl⟩ : ∃ l : MonoidAlgebra B (S.LevelClassGroup ⧸ U.toSubgroup) →ₗ[B] B, ∀ m, l m = ∑ a : S.LevelClassGroup ⧸ U.toSubgroup, f (S.out a.out) • m.coeff a :=
    ⟨∑ a : S.LevelClassGroup ⧸ U.toSubgroup, f (S.out a.out) • (MonoidAlgebra.basis _ B).coord a, fun m => LinearMap.sum_apply _ _ _⟩
  refine ⟨l (psum j W), by simp [hl], fun k => ?_⟩
  obtain ⟨m, hm⟩ := exists_pow l k
  obtain ⟨t, mem, ht⟩ := lim j m
  refine ⟨l t, (AddSubgroup.closure_le (.comap (ι.toAddMonoidHom.comp l.toAddMonoidHom) (.closure (Set.range fun g => (Q.mat g).trace)))).2 ?_ mem, ?_⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨D, hD⟩ := M.sim
    have : ι (σ g).trace = (Q.mat g).trace := by rw [AddMonoidHom.map_trace, hD, Matrix.trace_mul_comm, Units.inv_mul_cancel_left]
    change ι (l (tw _ _ g).trace) ∈ AddSubgroup.closure _
    rw [tw_apply, fin_snd, Matrix.trace_smul, MatRep.map_apply, ← AddMonoidHom.map_trace, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul,
      show ∀ a, l (.single a 1) = f (S.out a.out) by simp [hl, Finsupp.single_apply], smul_eq_mul, map_mul, this, map_intCast, ← zsmul_eq_mul']
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (f := fun g => (Q.mat g).trace) g)) _
  · rw [← map_sub]; exact (Ideal.mul_le_inf (hm _ ht)).1

theorem limit {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] [IsLocalRing R] [IsArtinianRing R] (P : Th.ComplexesTheorems) (h : IsSelmer Th Ξ)
    (x : Pt O (S.Tor (n + 1)) A) [IsLocalHom x] (G : Good Th 𝔰 Q (x.map (algebraMap A R))) (fl : IsFlagged S A Q) {γ f} (hγ : Axis S γ) (hf : IsTestFn S f)
    (frac : ∀ b : R, ∃ c, IsUnit (algebraMap A R c) ∧ ∃ a, algebraMap A R c * b = algebraMap A R a) (j) : ∃ N : Submodule A R, N.FG ∧ ∀ k : ℕ,
      ∃ t ∈ AddSubgroup.closure (Set.range fun g => (Q.mat g).trace), mass S γ j f Ξ (x.map (algebraMap A R)) - t ∈ maximalIdeal A ^ k • N := by
  have hp : (p : A) ∈ maximalIdeal A := by simpa only [map_natCast] using map_nonunit x _ (Lo.p_mem_max (p := p))
  obtain ⟨ρ, hρ, e⟩ := exists_rep hp fl
  obtain ⟨ρ', D, c, hD, tr⟩ := ResiduallyTrivialModel.exists_scale hρ.cont frac (fun pos => by
      obtain ⟨i, -, l, -⟩ := h.seed.seed.seed (Fin.last n) pos
      by_contra! no
      obtain ⟨w, hw⟩ := E.nonempty_Pbar
      refine l.free w ((IsBalanced.xi F.le S.isLevel).lower hw).1 fun g _ => ?_
      rw [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull]
      generalize (S.glob i / S.glob (Fin.last n)) (S.toCl g) = t
      by_contra m
      exact no _ (map_nonunit x _ (Lo.of_sub_one t)) ((G.1.near.over G.2.1).2 _ m))
    (fun g i k l => by
      rw [e, GPt.mat, toMat_apply, wt_update Q.t (j := ⟨k, by omega⟩) ⟨le_rfl, l⟩, mul_assoc]
      exact Ideal.mul_mem_right _ _ (G.2.2.t_mem _))
    fun g i => ⟨_, map_nonunit x _ (Lo.of_sub_one (S.glob i (S.toCl g))), by
      rw [e, GPt.mat, toMat_apply, wt_self, one_mul, map_sub, map_sub, map_one, map_one, sub_sub_sub_cancel_right]; exact G.2.2.diag g i⟩
  obtain ⟨B, _, _, _, ι, σ, _, _, inj, cont, hσ, triv⟩ := ResiduallyTrivialModel.exists_model c tr
  have M : IsMod S Q ι.toRingHom σ := by
    refine ⟨⟨?_, cont, fun g m => Matrix.map_injective inj ?_⟩, triv, ⟨D, fun g => by rw [← e, ← hD, ← hσ]; rfl⟩, ?_⟩
    · have := map_nonunit (algebraMap A B) _ hp; rwa [map_natCast] at this
    · simp only [hσ, hD, hρ.unr g m, mul_one, Units.mul_inv, Matrix.map_one ι (map_zero ι) (map_one ι)]
    · let _ := ι.toRingHom.toAlgebra
      exact fl.map (algebraMap A B) (IsCont.jacobson_le _) (.id R) fun a => (ι.commutes a).symm
  rw [show x.map (algebraMap A R) = (x.map (algebraMap A B)).map ι.toRingHom from RingHom.ext fun a => (ι.commutes _).symm] at G ⊢
  have : IsLocalHom (x.map (algebraMap A B)) := RingHom.isLocalHom_comp _ _
  obtain ⟨b, hb, lim⟩ := M.limit P h _ G hγ hf j
  refine ⟨LinearMap.range ι.toLinearMap, Submodule.fg_range _, fun k => ?_⟩
  obtain ⟨m, hm⟩ := exists_pow ι.toLinearMap k
  obtain ⟨t, mem, ht⟩ := lim m
  exact ⟨_, mem, by rw [hb, ← map_sub]; exact hm _ ht⟩

end ArtinianPointMasses

theorem mass_limit {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R] [IsArtinianRing R] {Th : Theory E O} (P : Th.ComplexesTheorems)
    {𝔰 : Ideal (S.𝔸 O (n + 1))} {Ξ : S.BoundedMeasures 𝔰} (h : IsSelmer Th Ξ) {γ f} (hγ : Axis S γ) (hf : IsTestFn S f) {x : Pt O (S.Tor (n + 1)) R}
    (hx : Th.IsPointOfSheet x) (hs : x.centre = 𝔰) (frac : ∀ b, ∃ c ∉ 𝔰, ∃ a, x c * b = x a) {Q : GPt F n R} (above : Q.Above x) (j : ℕ) :
    letI := x.toAlgebra
    IsFlagged S (S.𝔸 O (n + 1)) Q → ∃ N : Submodule (S.𝔸 O (n + 1)) R, N.FG ∧ ∀ k : ℕ,
      ∃ t ∈ AddSubgroup.closure (Set.range fun g => (Q.mat g).trace), mass S γ j f Ξ x - t ∈ maximalIdeal (S.𝔸 O (n + 1)) ^ k • N := fun fl =>
  letI := x.toAlgebra
  have : CA.IsCNL (S.𝔸 O (n + 1)) := {}
  ArtinianPointMasses.limit (A := S.𝔸 O (n + 1)) P h (.id _) ⟨hx, hs.le, above⟩ fl hγ hf (fun b => (frac b).imp fun c k => ⟨(hx.near.over hs.le).2 c k.1, k.2⟩) j

end ArtinAllFields.EisensteinLadder.PowerSumMasses
