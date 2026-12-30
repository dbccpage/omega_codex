import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.FrameComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.ArtinianProjector
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open CategoryTheory IsLocalRing Gal
open Pat (OO ultraLimitHom StageIndex₂)
open HomologicalComplex (homologyMap)
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp
variable {p : ℕ} [Fact p.Prime] {W R B κ : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S} [CommRing R] [Field κ] [CharZero κ] [CommRing B] [Algebra (𝕋 (OO W) D.K n) B] {s : 𝒰 (OO W) D.K n →+* κ}
  {f : (𝔱.fr n S).Ops 𝔱.𝔫} {ρ : B →+* κ} {x : B} {θ : (𝔱.fr n S).Ops 𝔱.𝔫 → κ}

variable (b 𝔶 𝔞 s f ρ x) in
structure IsUniv : Prop where
  et : Et (𝕋 (OO W) D.K n) ρ x
  mem : f ∈ (𝔱.fr n S).polys (𝔞.set n)
  ov : ∀ r, ρ (algebraMap _ B r) = s (data _ _ n r)
  ord : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (ψ : B →+* R) (σ : κ →+* ResidueField R), (∀ y, residue R (ψ y) = σ (ρ y)) →
    ψ (algebraMap _ B (uT (OO W) D.K n).w) = 0 → ∃ val, 𝔞.Deforms 𝔶 b ((𝔱.fr n S).ord _) (σ.comp s) (ψ.comp (algebraMap _ B)) val ∧
      𝔞.Cuts ((𝔱.fr n S).ord _) (ψ.comp (algebraMap _ B)) val ∧ ∀ T, val (T * f) = ψ x * val T
  lift : ∀ (R : Type) [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)] (g : _ →+* R) val μ, rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g →
    (𝔱.fr n S).Has (𝔱.crit n b S) g val → (∀ k : ℕ, residue R (val (f ^ k)) = μ ^ k) →
    (∀ Q : Polynomial _, Q.eval₂ ((residue R).comp g) μ = 0 → Q.eval₂ (s.comp (data _ _ n).toRingHom) (ρ x) = 0) → ∃ ψ : B →+* R, ψ.comp (algebraMap _ B) = g ∧ residue R (ψ x) = μ

set_option maxHeartbeats 600000 in
theorem exists_univ (G : 𝔞.Generic A 𝔶 b) (N : Nice (Cond.locus {} 𝔶 S) 𝔦 𝔶) (ks : RingHom.ker s = 𝔦)
    (mi : (𝔱.fr n S).Misses (𝔞.set n) (𝔱.comp n b S) (Cond.locus {} 𝔶 S) 𝔦)
    (line : ∃ val, 𝔞.Cuts ((𝔱.fr n S).ord _) ((gen 𝔦).comp (data (OO W) D.K n).toRingHom) val ∧ 𝔞.IsTheta 𝔶 (gen 𝔦) val)
    (has : (𝔱.fr n S).Has (𝔱.crit n b S) (s.comp (data _ _ n).toRingHom) θ) (th : 𝔞.IsTheta 𝔶 s θ)
    (rel : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker (s.comp (data (OO W) D.K n).toRingHom)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (𝕋 (OO W) D.K n) B) (f : _) (ρ : B →+* κ) (x : B), IsUniv b 𝔶 𝔞 s f ρ x ∧ ∀ k : ℕ, θ (f ^ k) = ρ x ^ k := by
  have r := G.toReady
  have dp := TowerConstituents.deep r
  have q := N.prime
  have q' : (hecke 𝔦).IsPrime := q.comap _
  let O := sys dp (𝔱.isFin dp G.fits _ (.head _))
  let X := sys dp (𝔱.isFin dp G.fits _ (.tail _ (.head _)))
  let X' := sys dp (𝔱.isFin dp G.fits _ (.tail _ (.tail _ (.head _))))
  have χ : X.Char (Sh.top (n + 1) 𝔱.𝔫.K) ((𝔱.fr n S).polys (𝔞.set n)) (fun a : HIx S => 𝔱.𝔫.hecke _ S _ a.1.1.1 a.2) (fun a => (uT _ _ n).rev a.1.1 a.2)
      (s.comp (data _ _ n).toRingHom) θ :=
    ⟨has.2, theta_mul r N ks th, fun a U => (has.1 a.1.1 a.1.2 a.2 U).1, fun R _ g a U m => polys_comm (τ := 𝔱.crit n b S) (g := g) letters m a.1.1.1 a.2 _⟩
  obtain ⟨U, hU, ⟨a, na, c, -, t⟩, z⟩ := mi
  obtain ⟨v, ⟨e, hon, su⟩, th'⟩ := line
  obtain ⟨σ, hσ⟩ := exists_gen s ks
  replace hon := hon.map σ
  rw [← RingHom.comp_assoc, hσ] at hon
  obtain ⟨vec, pr, va⟩ := hon.2
  have p0 := (Fact.out : p.Prime).ne_zero
  have ker (t) : s.comp (data _ _ n).toRingHom t = 0 ↔ gen (hecke 𝔦) t = 0 := (SetLike.ext_iff.1 ks _).trans (gen_zero (J := hecke 𝔦)).symm
  have p1 : gen (hecke 𝔦) p ≠ 0 := by rwa [Ne, ← ker, map_natCast, Nat.cast_eq_zero]
  have tri (R : Type) [CommRing R] (g : _ →+* R) (u k w) : InductionComplexes.Tri (O.op g) (X.op g) (X'.op g) := InductionComplexes.triangle_ord_crit_comp 𝔱 dp (Nat.succ_le_succ G.fits) g u k w
  have eq := theta_eq r N ks th (θ' := σ ∘ v) fun T m a c t => by rw [← hσ]; exact (σ.map_mul ..).symm.trans (congrArg σ (th' T m a c t))
  obtain ⟨f, hf, ne, z, B, _, _, ρ, x, val, u⟩ := χ.univ (O := O) (C' := X') p0 rel (tri κ _ (Nat.cast_ne_zero.2 p0).isUnit rel (ks.ge (N.ge (hasTheta 𝔞 r).w_mem))) ker hU
    (fun z => na (ks.le ((th U hU a c t).symm.trans (mul_eq_zero_of_right _ z)))) z (c := vec) (e := e.mapRange σ σ.map_zero) pr (fun V m => su V (Finsupp.support_mapRange m))
    fun V m => (va V).trans (eq V m)
  refine ⟨B, _, ‹_›, f, ρ, x, ⟨u.toEt, hf, u.ov, fun R _ _ _ ψ σ hψ w => ?_, fun R _ _ _ g v μ k h pw sp =>
    u.lift R g v μ k h.2 (fun a U => (h.1 a.1.1 a.1.2 a.2 U).1) pw (by rwa [← u.res_x])⟩, by rw [u.res_x]; exact χ.pow hf⟩
  have h := Frame.Has.map (τ := 𝔱.crit n b S) (g := algebraMap _ B) (val := val) ⟨fun v m i => u.eig (⟨v, m⟩, i), u.has⟩ ψ
  have k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker (ψ.comp (algebraMap (𝕋 (OO W) D.K n) B)) := fun t m => (congrArg ψ (u.ker m)).trans ψ.map_zero
  have ge (T) : (ψ ∘ val) (T * f) = ψ x * (ψ ∘ val) T := (congrArg ψ (u.gen T)).trans (ψ.map_mul ..)
  have un (t) : IsUnit (ψ.comp (algebraMap _ B) t) ↔ gen (hecke 𝔦) t ≠ 0 := by rw [← residue_ne_zero_iff_isUnit, RingHom.comp_apply, hψ, map_ne_zero, u.ov, Ne, ker]
  obtain ⟨m, nil⟩ := (X'.nil (by rwa [map_natCast] at p1) z un).exists
  refine ⟨ψ ∘ val, ⟨fun t => (hψ _).trans (congrArg σ (u.ov t)), k, ⟨h.1, ?_⟩, fun T m a c t => ?_⟩, ?_, ge⟩
  · exact Sys.Has.ord (C := X) (O := O) (C' := X') h.2 (tri R _ (by rwa [← un, map_natCast] at p1) k w) (((u.res x).2 (u.res_x.trans_ne ne)).map ψ) ge nil
  · simp only [RingHom.comp_apply, Function.comp_apply, hψ, u.theta T m, ← map_mul σ, th T m a c t]
  · obtain ⟨t, q, sw⟩ := u.proj
    have pf (g : _ →+* R) : Sh.Perf (p : R) ((𝔱.fr n S).cx ((𝔱.fr n S).ord 𝔱.𝔫) g) :=
      (𝔱.isFin dp G.fits _ (.head _)).choose_spec.perf (x := g.comp (𝔱.fr n S).x) (InductionComplexes.frame_datum_valid_of_isDeep _ dp) (InductionComplexes.frame_ae _ g) (.inl rfl)
    have ho := Sys.Has.ord (C := X) (O := O) (C' := X') h.2 (tri R _ (by rwa [← un, map_natCast] at p1) k w) (((u.res x).2 (u.res_x.trans_ne ne)).map ψ) ge nil
    obtain ⟨e', c, m⟩ := ho.cut (u := (p : R)) (pf _) (by rwa [← un, map_natCast] at p1) hf (s := t) (q := ψ ∘ q)
      (fun U V => by simp only [Function.comp_apply, ← map_mul ψ, ← map_sum ψ, sw]) (g₀ := σ.comp (s.comp (data _ _ n).toRingHom))
      (RingHom.ext fun t => (hψ _).trans (congrArg σ (u.ov t))) (hon.map σ).2 (fun V m => su V (Finsupp.support_mapRange (Finsupp.support_mapRange m)))
      fun V m => (hψ _).trans (congrArg σ ((u.theta V m).trans (eq V m).symm))
    exact ⟨e', ⟨h.1, c⟩, m⟩

theorem IsUniv.branch {C : Cut n} (u : IsUniv (C.c + b) 𝔶 𝔞 s f ρ x) (G : 𝔞.Generic A 𝔶 (C.c + b)) (h : 𝔞.AtEdge 𝔶 b C 𝔦) (N : Nice (Cond.locus {} 𝔶 S) 𝔦 𝔶)
    (ks : RingHom.ker s = 𝔦) (th : 𝔞.IsTheta 𝔶 s θ) (θf : θ f = ρ x) {I} (hI : I = 𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S)))
    (ribbonData : IsRibbon (uT _ D.K n).w I (hecke ((blk D (C.c + b)).locus 𝔶 S))) (no : IsNoetherianRing (_ ⧸ ⨅ m, I m))
    {L : Type} [CommRing L] [IsDomain L] {γ : _ →+* L} (germ : LocalRingUniversalProperty.IsGerm ((blk D (C.c + b)).locus 𝔶 S) 𝔦 γ) {ε : L →+* κ} (hε : ∀ a, ε (γ a) = s a) :
    ∃ (N : Ideal B) (π : B ⧸ N →+* L), IsBranch (uT _ D.K n).w I (data _ _ n).toRingHom ((blk D (C.c + b)).locus 𝔶 S) 𝔦 γ π ∧
      (∀ y, ε (π (Ideal.Quotient.mk N y)) = ρ y) ∧ (∀ k : ℕ, N ≤ RingHom.ker ρ ^ k) ∧ ∀ r ∈ ⨅ m, I m, algebraMap _ (B ⧸ N) r = 0 := by
  obtain ⟨y, εy, hy⟩ := exists_val G germ N hε th u.mem
  rw [θf] at εy
  have H := hasThetaY G
  have := H.line.prime
  have ev (Q : Polynomial _) : ε (Q.eval₂ (γ.comp (data (OO W) D.K n).toRingHom) y) = Q.eval₂ (s.comp (data _ _ n).toRingHom) (ρ x) := by
    rw [Polynomial.hom_eval₂, εy, ← RingHom.comp_assoc, show ε.comp γ = s from RingHom.ext hε]
  refine (u.et.branch (f := (data (OO W) D.K n).toRingHom) (Branches₂.nice G.unob (Branches₂.std_blk _)).prime germ ribbonData no hy (fun Q un => ?_) gen_frac (fun Q z R _ _ _ ψ σ e w => ?_)
    fun m r ne => ?_).imp fun N => .imp fun π ⟨β, e, l⟩ => ⟨β, u.et.ext (f := ε.comp (π.comp (Ideal.Quotient.mk N)))
      (RingHom.ext fun r => (congrArg ε (β.comm r)).trans ((hε _).trans (u.ov r).symm)) ((congrArg ε e).trans εy), l⟩
  · obtain ⟨a, v, hv, e⟩ := germ.assoc (Q.eval₂ (γ.comp (data (OO W) D.K n).toRingHom) y)
    rw [u.et.res, Polynomial.aeval_def, Polynomial.hom_eval₂, show ρ.comp (algebraMap _ B) = s.comp (data _ _ n).toRingHom from RingHom.ext u.ov, ← ev, e, map_mul, hε] at un
    rw [e]; exact hv.mul (germ.unit.2 fun m => right_ne_zero_of_mul un (ks.ge m))
  · replace w := w _ (Ideal.mem_span_singleton_self _)
    obtain ⟨val, d, cu, ge⟩ := u.ord R ψ σ e w
    have ks' := (RingHom.ker_comp_of_injective s σ.injective).trans ks
    obtain ⟨U, m, a, c⟩ := exists_op H d.has (le_sup_left.trans d.ker) (fun r m => (residue_eq_zero_iff _).1 ((d.ov r).trans (ks'.ge (germ.le m)))) u.mem ge Q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← a]
    exact (h.values R _ _ val ks' d w).1 cu U m (c.trans z)
  · subst hI
    simp only [ComplexChoices.family, Ideal.mem_iInf, not_forall] at ne
    obtain ⟨R, _, _, g, pt, nr, e, w, ne⟩ := ne
    have := pt.art
    obtain ⟨val, cr, od⟩ := pt.has
    obtain ⟨σ, hσ⟩ := exists_gen (J := hecke ((blk D (C.c + b)).locus 𝔶 S)) ((residue R).comp g) (by rw [← RingHom.comap_ker, ker_residue, e])
    rw [← hσ] at od
    obtain ⟨t, ht⟩ := H.line.exists_hom H.letter
    obtain ⟨ψ, a, c⟩ := u.lift R g val (σ ((𝔱.fr n S).theta _ f)) pt.ker cr
      (fun k => (congrFun (H.line.unique σ od) _).trans (by rw [← map_pow, ← ht ⟨f, u.mem⟩, ← map_pow, ht]; rfl)) fun Q z => by
        rw [← hσ, ← Polynomial.hom_eval₂, map_eq_zero, ← hy] at z
        rw [← ev, z, map_zero]
    refine ⟨R, _, ‹_›, ψ, σ, ?_⟩
    rw [a]
    refine ⟨hσ.symm, c, fun r m => ?_, (RingHom.congr_fun a r).trans_ne ne⟩
    simp only [ComplexChoices.family, Ideal.mem_iInf] at m
    exact m R _ _ g pt nr e w

theorem noeth_of_finite {T : Type} [CommRing T] [IsNoetherianRing T] {g : T →+* R} (h : g.Finite) : IsNoetherianRing R :=
  let _ := g.toAlgebra; have : Module.Finite T R := h; .of_finite T R

theorem prod_facts {T E : Type} [CommRing T] [CommRing E] {w J} {I : ℕ → Ideal T} (ribbonData : IsRibbon w I J) (i : T →+* E) {P : ℕ → Ideal E} {Q 𝔯 : Ideal E}
    (e : ∀ m, P m = (I m).map i ⊔ Q) {w'} (hw : w' - i w ∈ Q) (q : 𝔯.IsPrime) (l : ∀ r, i r ∈ 𝔯 → r ∈ J) {g : E →+* R} (k : Q ≤ RingHom.ker g)
    (dv : ∀ m, ∀ r ∈ I m, g (i w) ^ m ∣ g (i r)) : Antitone P ∧ (∀ m, w' ^ m ∈ P m) ∧ (∀ m, P 1 ≤ sat (P m ⊔ .span {w'}) 𝔯) ∧ ∀ m, ∀ r ∈ P m, g w' ^ m ∣ g r := by
  obtain rfl := funext e
  refine ⟨fun _ _ l => sup_le_sup_right (Ideal.map_mono (ribbonData.anti l)) _,
    fun m => Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem i (BranchToFlatRibbon.w_pow ribbonData m), _, Q.mem_of_dvd (sub_dvd_pow_sub_pow _ _ m) hw, by simp⟩,
    fun m => sup_le (Ideal.map_le_iff_le_comap.2 fun r h => ?_) ((le_sup_of_le_left le_sup_right).trans (le_sat q)), fun m r h => ?_⟩
  · obtain ⟨u, hu, t, h⟩ := ribbonData.flat m r h
    exact (LocalRingUniversalProperty.sat_sup q).2 ⟨i u, mt (l u) hu, i t, Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem i h, _, Q.mul_mem_left (-i t) hw, by simp only [map_sub, map_mul]; ring⟩⟩
  · rw [(RingHom.sub_mem_ker_iff g).1 (k hw)]
    exact Ideal.mem_span_singleton.1 (sup_le (c := (Ideal.span {g (i w) ^ m}).comap g) (Ideal.map_le_iff_le_comap.2 fun r h => Ideal.mem_span_singleton.2 (dv m r h))
      (k.trans (Ideal.ker_le_comap g)) h)

theorem exists_germ {Y 𝔭 : Ideal R} [pr : 𝔭.IsPrime] (q : Y.IsPrime) (l : Y ≤ 𝔭) {s : R →+* κ} (k : RingHom.ker s = 𝔭) :
    IsDomain (Localization.AtPrime 𝔭 ⧸ Y.map (algebraMap R (Localization.AtPrime 𝔭))) ∧
    LocalRingUniversalProperty.IsGerm Y 𝔭 (algebraMap R (Localization.AtPrime 𝔭 ⧸ Y.map (algebraMap R (Localization.AtPrime 𝔭)))) ∧
    ∃ (δ : 𝔭.ResidueField →+* κ) (ε : Localization.AtPrime 𝔭 ⧸ Y.map (algebraMap R (Localization.AtPrime 𝔭)) →+* 𝔭.ResidueField),
      (∀ a, δ (algebraMap R _ a) = s a) ∧ (∀ a, δ.comp ε (algebraMap R _ a) = s a) ∧ ∀ y, ε (Ideal.Quotient.mk _ y) = residue _ y := by
  have g := LocalRingUniversalProperty.germ_bot pr
  have := g.isPrime q bot_le l
  obtain ⟨δ, e⟩ : ∃ δ : 𝔭.ResidueField →+* κ, ∀ a, δ (algebraMap R _ a) = s a :=
    ⟨Ideal.ResidueField.lift 𝔭 s k.ge fun a n => Ne.isUnit fun z => n (k.le z), fun _ => Ideal.ResidueField.lift_algebraMap ..⟩
  exact ⟨inferInstance, g.quot bot_le, δ, Ideal.Quotient.lift _ (residue _) fun x h => (residue_eq_zero_iff _).2 (g.max.le (Ideal.map_mono l h)), e, e, fun _ => rfl⟩

theorem exists_branch {C : Cut n} (E : 𝔞.Edge A 𝔶 b C 𝔦) (h : 𝔞.AtEdge 𝔶 b C 𝔦) [ArtinSoluble.CA.IsCNL R] [CharZero (ResidueField R)] {s : _ →+* ResidueField R} (ks : RingHom.ker s = 𝔦) {g val}
    (d : 𝔞.Deforms 𝔶 (C.c + b) (𝔱.crit n (C.c + b) S) s g val) (mi : (𝔱.fr n S).Misses (𝔞.set n) (𝔱.comp n (C.c + b) S) (Cond.locus {} 𝔶 S) 𝔦)
    {I} (hI : I = 𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S)))
    (ribbonData : IsRibbon (uT _ D.K n).w I (hecke ((blk D (C.c + b)).locus 𝔶 S))) (no : IsNoetherianRing (_ ⧸ ⨅ m, I m))
    {L : Type} [CommRing L] (_ : IsDomain L) {γ : _ →+* L} (germ : LocalRingUniversalProperty.IsGerm ((blk D (C.c + b)).locus 𝔶 S) 𝔦 γ) {ε : L →+* ResidueField R} (hε : ∀ a, ε (γ a) = s a) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (𝕋 (OO W) D.K n) B) (π : B →+* L) (φ : B →+* R), Algebra.EssFiniteType (𝕋 (OO W) D.K n) B ∧
      IsBranch (uT _ D.K n).w I (data _ _ n).toRingHom ((blk D (C.c + b)).locus 𝔶 S) 𝔦 γ π ∧ (∀ r ∈ ⨅ m, I m, algebraMap _ B r = 0) ∧ (∀ r, φ (algebraMap _ B r) = g r) ∧
      (∀ x, ε (π x) = residue R (φ x)) ∧ ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] (ψ : B →+* R') (g₃ : C.𝕋₃ (OO W) D.K →+* R')
        (σ : ResidueField R →+* ResidueField R'), (∀ r, ψ (algebraMap _ B r) = g₃ (C.in₀ _ _ r)) → (∀ x, residue R' (ψ x) = σ (residue R (φ x))) →
        (∀ x, residue R' (g₃ x) = σ (s (C.data₃ _ _ x))) → C.prod ⊥ (hecke (Cond.all _ C.k' {} S)) ≤ RingHom.ker g₃ →
        g₃ (C.in₀ _ _ (uT _ _ n).w) = 0 → ∀ r ∈ hecke 𝔦, ψ (algebraMap _ B r) = 0 := by
  have N := nice_sheet E.whole.toReady (Branches₂.std_edgeDivisor (C.c + b) C.edge)
  rw [← E.eq] at N
  have ov : (residue R).comp g = s.comp (data _ _ n).toRingHom := RingHom.ext d.ov
  obtain ⟨B, _, _, f, ρ, x, u, pw⟩ := exists_univ E.whole N ks mi h.line (by rw [← ov]; exact d.has.map _) d.theta
    (by rw [← ov, ← RingHom.comap_ker]; exact d.ker.trans (Ideal.ker_le_comap g))
  obtain ⟨K, π, β, hπ, l, z⟩ := u.branch E.whole h N ks d.theta (by simpa only [pow_one] using pw 1) hI ribbonData no germ hε
  obtain ⟨φ, c, e⟩ := u.lift R g val _ d.ker d.has pw fun Q => by rw [ov]; exact id
  have red : ∀ y, residue R (φ y) = ρ y := u.et.ext (f := (residue R).comp φ) (by rw [RingHom.comp_assoc, c, ov]; exact (RingHom.ext u.ov).symm) e
  have := u.et.ess
  refine ⟨B ⧸ K, inferInstance, inferInstance, π, Ideal.Quotient.lift K φ fun y m => ?_, inferInstance, β, z, RingHom.congr_fun c,
    Ideal.Quotient.mk_surjective.forall.2 fun y => (hπ y).trans (red y).symm, fun R' _ _ _ ψ g₃ σ c e₁ e₂ k => ?_⟩
  · exact (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le <| Ideal.mem_iInf.2 fun k => Ideal.le_comap_pow φ k <|
      Ideal.pow_right_mono (I := RingHom.ker ρ) (J := (maximalIdeal R).comap φ) (fun y m => (residue_eq_zero_iff (φ y)).1 ((red y).trans m)) k (l k m)
  intro w
  obtain ⟨val, d, -⟩ := u.ord R' (ψ.comp (Ideal.Quotient.mk K)) σ (fun y => (e₁ _).trans (congrArg σ (red y))) ((c _).trans w)
  exact (h.values R' _ _ val ((RingHom.ker_comp_of_injective s σ.injective).trans ks) d ((c _).trans w)).2 g₃ (RingHom.ext fun r => (c r).symm) e₂
    (sup_le k (Ideal.map_le_iff_le_comap.2 fun r m => (c r).symm.trans (d.ker (Ideal.mem_sup_left m))))
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
