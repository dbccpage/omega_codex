import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.PointCases
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {S : D.K.Lev} {W R : Type} (C : Type)
  [CommRing W] [EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [IsAddTorsionFree R]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {e : W →+* ℂ_[p]} {𝔨 : MC.GlobalChoices₂ D.B} {dual : Bool} {Θ : MC.Sys D.K R} {v : D.B.PrimesAboveP D.K.K} (deep : S.IsDeep)
include deep

theorem ordinary_tw [IsDomain R] {𝔫} {𝔣 : RankInduction₂.Frame W n S} {g : _ →+* R} [IsLocalHom g] (cs : Consts g e) {θ} (ch : MC.IsOpChar 𝔣 𝔫 g θ)
    {𝔬 : MC.FieldChoices 𝔨 𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys 𝔣 θ Θ) {h} (wt : HasCrystallineWeights 𝔣 g v dual h) :
    ∃ a ≠ (0 : R), ∃ ω : Rˣ, (∀ w, (Blk.recip w).val = p → ω = ∏ i, chars 𝔣 g v dual i (Blk.weilToGalois w)) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → Nonempty (𝒯.Ext (𝔬.M v) 𝔨.s (ref R h) (push _ π (Θ T))) ∧
        ∀ x : BanachAlgebraPoint p R C, x.Fits g e → ∀ η : 𝒯.G →* Rˣ, Find.IsTw η → ∀ z : v.Kˣ, z.val = p →
          ∃ f, 𝒯.Continues (𝔬.M v) 𝔨.s (bound h) (ref R h) (ω * η (𝒯.S.π z) ^ (n + 1)) (a • MC.tw (p := p) η (push _ π (Θ T))) x f ∧
          ∀ i χ (δ : _ → R), (∀ w, δ (Blk.weilToGalois w) = η (𝒯.S.π (Blk.recip w)) * chars 𝔣 g v dual i (Blk.weilToGalois w)) → 𝒯.Collides 𝔨.s h (h i) δ x χ → f χ = 0 := open Find in by
  choose j hj using exists_j cs
  obtain ⟨_, _, _, al⟩ := exists_alg (alg g (j v) (0 : 𝔣.Λ))
  have := tower (hj v) al cs
  have h0 : algebraMap (Polynomial (NormalClosureIntegers v.K)) R .X = 0 := by rw [al, alg_X, RingHom.map_zero]
  obtain ⟨a, 𝒱, Q, ϖ, q, z, ra, un, rfl, -, lo, cr, sh⟩ := ordinary_shows deep cs ch kind sys wt (hj v) al
  obtain ⟨k, hp⟩ := norm_p un
  refine ⟨a, ra.ne_zero, _, cr.det hp, fun T le 𝒯 π at_ => ⟨?_, fun x fit η tw z hz => ?_⟩⟩ <;> specialize sh T le 𝒯 π at_
  · obtain ⟨_, -, ε, -⟩ := sh 0
    exact (ext_of_smul ra (exists_ext_ref_edge_eq h0 ε).choose).nonempty
  obtain ⟨f, c, z⟩ := (sh 0).final (Piece.isSub (par _ _ _) Q) un (h0 ▸ .zero) (ptW (hj v) al fit) cr (cr.det hp) tw hz
  rw [tw.smul] at c
  exact ⟨f, continues_reference_of_continues_hiIn h0 big_le c,
    fun i χ δ hδ ⟨m, big, neg, eq⟩ => z i (sh i) χ m big (inRange_crit (P := par _ _ _) (Q := Q) (fun f => (lo _).2 ⟨f, rfl⟩) big (neg · · 0)) fun w => by rw [← hδ, eq]⟩

theorem ordinary [IsDomain R] {𝔫} {𝔣 : RankInduction₂.Frame W n S} {g : _ →+* R} [IsLocalHom g] (cs : Consts g e) {θ} (ch : MC.IsOpChar 𝔣 𝔫 g θ)
    {𝔬 : MC.FieldChoices 𝔨 𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys 𝔣 θ Θ) {h} (wt : HasCrystallineWeights 𝔣 g v dual h) :
    ∃ a ≠ (0 : R), ∃ ω : Rˣ, (∀ w, (Blk.recip w).val = p → ω = ∏ i, chars 𝔣 g v dual i (Blk.weilToGalois w)) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → Nonempty (𝒯.Ext (𝔬.M v) 𝔨.s (ref R h) (push _ π (Θ T))) ∧
        ∀ x : BanachAlgebraPoint p R C, x.Fits g e → ∃ f, 𝒯.Continues (𝔬.M v) 𝔨.s (bound h) (ref R h) ω (a • push _ π (Θ T)) x f ∧
          ∀ i χ, 𝒯.Collides 𝔨.s h (h i) (chars 𝔣 g v dual i) x χ → f χ = 0 := open Find in by
  obtain ⟨a, ne, ω, hω, k⟩ := ordinary_tw C deep cs ch kind sys wt
  refine ⟨a, ne, ω, hω, fun T le 𝒯 π at_ => (k T le 𝒯 π at_).imp_right fun k x fit => (k x fit 1 isTw_one _ (exists_p v.K).choose_spec).imp fun f h => ?_⟩
  simp only [MonoidHom.one_apply, one_pow, mul_one, tw_one, Units.val_one, one_mul] at h
  exact ⟨h.1, fun i χ => h.2 i χ _ fun _ => rfl⟩

theorem ordinary_form [IsDomain R] {𝔫} {𝔣 : RankInduction₂.Frame W n S} {g : _ →+* R} [IsLocalHom g] (cs : Consts g e) {θ} (ch : MC.IsOpChar 𝔣 𝔫 g θ)
    {𝔬 : MC.FieldChoices 𝔨 𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys 𝔣 θ Θ) {h} (wt : HasCrystallineWeights 𝔣 g v dual h) [Algebra (Polynomial (NormalClosureIntegers v.K)) (𝕆 R)]
    (al : ∀ (Q : Polynomial (NormalClosureIntegers v.K)) b, e b = ((Q.coeff 0).1 : ℂ_[p]) → algebraMap _ (𝕆 R) Q = algebraMap R _ (scalars g b)) :
    ∃ a ≠ (0 : R), ∃ (P : Par (n + 1)) (Q : Piece v.K P.s P.𝒱), P.s = 𝔨.s ∧ P.twistedWeights = h ∧ P.big ≤ bound h ∧ P.o = (inP v == dual) ∧ P.k = cond P.o P.𝒱.low (-P.𝒱.shift) ∧
      (∀ f, f ∈ Q.hi ↔ ∃ r, f - Crit.ofRow P.s P.𝒱 r ∈ Q.lo) ∧ (∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : Polynomial (NormalClosureIntegers v.K)) • g) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → ∃ (ε : 𝒯.Ext (𝔬.M v) 𝔨.s (ref R h) (push _ π (Θ T))) (Z : _),
        HasBdry (𝔬.M v) P Q.ρ 𝒯.S Z (ε.m.edge (a • ε.θ)) ∧ ∀ w, (Blk.recip w).val = p →
          Eig (𝔬.M v) P Q.ρ 𝒯.S Z (P.ctr Q.ρ (Blk.recip w)) 1 (algebraMap R _ (∏ i, chars 𝔣 g v dual i (Blk.weilToGalois w))) := open Find in by
  choose j hj using exists_j cs
  obtain ⟨_, al'⟩ : ∃ _ : Algebra (Polynomial (NormalClosureIntegers v.K)) R, algebraMap _ R = alg g (j v) (0 : 𝔣.Λ) := ⟨RingHom.toAlgebra _, rfl⟩
  have := tower (hj v) al' cs
  have : IsScalarTower (Polynomial (NormalClosureIntegers v.K)) R (𝕆 R) := .of_algebraMap_eq fun Q => by
    rw [al Q _ (hj v _), al', ← pt_scalar 𝔣, alg, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero]; rfl
  obtain ⟨a, 𝒱, Q, ϖ, q, z, ra, un, rfl, hi, lo, cr, sh⟩ := ordinary_shows deep cs ch kind sys wt (hj v) al'
  obtain ⟨k, hp⟩ := norm_p un
  refine ⟨a, ra.ne_zero, par 𝔨.s 𝒱 (inP v == dual), Q, rfl, rfl, big_le, rfl, rfl, hi, lo, fun T le 𝒯 π at_ => ?_⟩
  obtain ⟨_, -, ε, Z, bd, eig⟩ := sh T le 𝒯 π at_ 0
  obtain ⟨ε₁, e₁⟩ := exists_ext_ref_edge_eq (by rw [al', alg_X, RingHom.map_zero]) ε
  obtain ⟨ε₂, e₂⟩ := ext_of_smul ra ε₁
  refine ⟨ε₂, Z, by rwa [e₂, e₁], fun w hw => ?_⟩
  have c := eig.centre (Piece.isSub (par _ _ _) Q) un (hw ▸ hp) (.inl hw)
  rwa [cyc_p hw, one_zpow, one_mul, cr.det hp w hw] at c

variable (𝔱 : RankInduction₂.ComplexChoices W D) {g : RankInduction₂.𝕋 (OO W) D.K (2 * D.b) →+* R} [IsLocalHom g] (cs : Consts g e) (hj : ∀ u a, e (𝔱.j u a) = (a : PadicAlgCl p))
  (rel : RankInduction₂.rel₀ _ _ S ⊔ RankInduction₂.relWt _ _ (RankInduction₂.blk D 0) ≤ RingHom.ker g) {θ : (𝔱.fr (2 * D.b) S).Ops 𝔱.𝔫 → R}
include cs hj rel

theorem companion [IsDomain R] (ch : MC.IsOpChar _ 𝔱.𝔫 g θ) {k : Type} [Field k] {r : R →+* k} (inj : Function.Injective r) {d}
    {y : ((𝔱.fr _ S).cx (𝔱.comp _ 0 S) (r.comp g)).homology d} (ℓ : _ →ₗ[k] k)
    {Z} (cen : ∀ T ∈ Z, MC.Central 𝔱.𝔫 T) (occ : ∀ T ∈ (𝔱.fr _ S).polys Z, ℓ ((HomologicalComplex.homologyMap ((𝔱.fr _ S).op (𝔱.comp _ 0 S) (r.comp g) T) d).hom y) = r (θ T)) :
    ∃ v : D.B.PrimesAboveP D.K.K, D.B.place v.emb ∈ D.V ∧ ∃ 𝔰 ∈ cmType v.K !inP v, ∃ a ≠ (0 : R), ∀ (𝔨 : MC.GlobalChoices₂ D.B) (𝔬 : MC.FieldChoices 𝔨 𝔱.𝔫) 𝔷 (Θ : MC.Sys D.K R),
      𝔨.s = inP v → IsKind 𝔬 (!inP v) 𝔷 → 𝔷.IsSys _ θ Θ → ∀ T ≥ 𝔷.X ⊔ S,
      (∀ c : MC.ThetaCoefficientIndex D.K, c.S = T → (∀ a, IsOfFinOrder a → a ∈ c.U) → ∃ c', c.Terms c' ∧ 𝔷.seq (𝔱.fr _ S) c' ∈ Z) → ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → ∀ x : BanachAlgebraPoint p R C, x.Fits g e →
      ∀ ω : Rˣ, (∀ w, (Blk.recip w).val = p → ω = ∏ i, chars (𝔱.fr _ S) g v (!inP v) i (Blk.weilToGalois w)) →
      ∃ f, 𝒯.Continues (𝔬.M v) 𝔨.s (bound D.h) (ref R D.h) ω (a • push _ π (Θ T)) x f ∧ ∀ (χ : Chars 𝒯.G C) (m : Emb p v.K → ℤ),
        (∀ σ ∈ cmType v.K 𝔨.s, bound D.h ≤ m σ) → m 𝔰 + D.h 0 ≤ 1 → (∀ σ ∈ cmType v.K !𝔨.s, σ ≠ 𝔰 → m σ + D.h 0 ≤ 0) →
        (∀ w, (χ (𝒯.S.π (Blk.recip w)) : C) • x.baseRingHom₂ (chars (𝔱.fr _ S) g v (!inP v) (.last _) (Blk.weilToGalois w)) =
          algebraMap ℂ_[p] _ (Blk.mono (m · - D.h 0) (Blk.recip w))) → f χ = 0 := open Find in by
  replace occ := holdsW_of_frame (τ := 𝔱.comp _ 0 S) (g := r.comp g) (fun _ a => OccursAsMatrixCoefficient (SetLike.coe ((𝔱.fr _ S).polys Z)) (r ∘ θ) fun T => hmap (a T) d) ⟨y, ℓ, occ⟩
  clear ℓ y
  obtain ⟨t, rfl⟩ := StandardTie.onto 𝔱
  obtain ⟨Q, lo, u, 𝔰, I, rz, sub, hi, lo', top⟩ := companion_top deep t ch inj cen occ (FractionRing R)
  obtain ⟨_, _, _, al⟩ := exists_alg (alg g (t.j u) (0 : (t.fr _ S).Λ))
  have := tower (hj u) al cs
  have h0 : algebraMap (Polynomial (NormalClosureIntegers (t.U.pr u).K)) R .X = 0 := by rw [al, alg_X, RingHom.map_zero]
  obtain ⟨a, ra, sh⟩ := top.shows deep cs t.toTie.V.gap rz le_rfl (fun _ => LocalMonoidModule.isAct_of _ _ _ (piece_act (Q u))) (hj u) al (flat_zero _) (Q u) (by rw [pow_one]; exact lo u)
    fun R _ a _ => by rw [a.map_zero]; exact acts_piece ..
  clear top occ rz
  have cr := (t.hasUnramifiedWeights_of_le_ker rel).isCrys u (t.U.s u) (!inP (t.U.pr u))
  rw [Bool.beq_not_self] at cr
  refine ⟨t.U.pr u, t.mem_V.2 ⟨u, rfl⟩, 𝔰, t.U.s_eq u ▸ sub (by simp), a, ra.ne_zero, fun 𝔨 𝔬 𝔷 Θ hs kind sys T le mem 𝒯 π at_ x fit ω hω => ?_⟩
  rw [← t.U.s_eq] at hs
  replace sh := sh hs.symm (Bool.beq_not_self _).symm kind sys le (fun c a b => (mem c a b).imp fun _ h => ⟨h.1, Subring.subset_closure (.inl h.2)⟩) at_ (.last _) 0
    (by rw [Equiv.subRight_apply, cond_false, sub_eq_iff_eq_add, Fin.last_add_one]) (.inl rfl)
  obtain ⟨f, c, z⟩ := sh.final (Piece.isSub (par _ _ _) (Q u)) (t.U.unif u) (h0 ▸ .zero) (ptW (hj u) al fit) cr hω isTw_one (exists_p _).choose_spec
  replace c := continues_reference_of_continues_hiIn h0 big_le c
  replace z (χ m big one neg) := z _ sh χ m big (inRange_comp (P := par _ _ false) (Q := Q u) (lo u) big rfl sub hi lo' one neg)
  simp only [MonoidHom.one_apply, one_pow, mul_one, tw_one, Units.val_one, one_mul, t.par_weights_eq_of_standardTie] at c z
  rw [← Fin.rev_zero, h_rev] at z
  rw [hs]; exact ⟨f, c, z⟩

theorem critical_tw {Q : Type} [CommRing Q] [Algebra R Q] [IsFractionRing R Q] [IsLocalRing Q] [IsArtinianRing Q] {m : ℕ}
    (flat : ∀ a : Q, g (RankInduction₂.uT _ _ _).w ^ m • a = 0 ↔ ∃ b, a = g (RankInduction₂.uT _ _ _).w • b) {word val}
    (on : (𝔱.fr _ S).CutsOutRankOneEigenmodule (𝔱.crit _ 0 S) ((algebraMap R Q).comp g) word val) (hθ : ∀ T, algebraMap R Q (θ T) = θ 1 • val T)
    {𝔬 : MC.FieldChoices 𝔨 𝔱.𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys _ θ Θ) (hv : D.B.place v.emb ∈ D.V) (hs : 𝔨.s = inP v) :
    ∃ (a : R) (ω : Rˣ) (φ : GL (Fin D.N) v.K → R), IsRegular a ∧ EF.Op.IsCont (maximalIdeal R) φ ∧
      (∀ w, (Blk.recip w).val = p → g (RankInduction₂.uT _ _ _).w ∣ ω - ∏ i, chars (𝔱.fr _ S) g v dual i (Blk.weilToGalois w)) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → ∀ x : BanachAlgebraPoint p R C, x.Fits g e → ∀ η : 𝒯.G →* Rˣ, Find.IsTw η → ∀ z : v.Kˣ, z.val = p →
        ∃ f, 𝒯.Continues (𝔬.M v) 𝔨.s (bound D.h) φ (ω * η (𝒯.S.π z) ^ D.N) (a • MC.tw (p := p) η (push _ π (Θ T))) x f ∧
          (dual = inP v → ∀ i ≠ 0, ∀ χ (δ : _ → R), (∀ w, δ (Blk.weilToGalois w) = η (𝒯.S.π (Blk.recip w)) * chars (𝔱.fr _ S) g v dual i (Blk.weilToGalois w)) →
            𝒯.Collides 𝔨.s D.h (D.h i) δ x χ → f χ = 0) ∧
          ∀ (R' : Type) [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R'] (j : R →+* R') [IsLocalHom j],
            (∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) → j (g (RankInduction₂.uT _ _ _).w) = 0 → ∀ (x' : BanachAlgebraPoint p R' C) (r : x.A →A[C] x'.A),
            (∀ b, r (x.ι b) = x'.ι (MC.𝕆.map j b)) →
            𝒯.Continues (𝔬.M v) 𝔨.s (bound D.h) (ref R' D.h) ((ω * η (𝒯.S.π z) ^ D.N).map j) (MC.measureRingMap j (a • MC.tw (p := p) η (push _ π (Θ T)))) x' (r ∘ f) := open Find in by
  obtain ⟨t, rfl⟩ := StandardTie.onto 𝔱
  obtain ⟨u, rfl⟩ := t.mem_V.1 hv
  rw [← t.U.s_eq] at hs
  rw [← pt_w (t.fr _ S)] at flat ⊢
  obtain ⟨_, _, _, al⟩ := exists_alg (alg (𝔣 := t.fr _ S) g (t.j u) (.X (t.fr _ S).w))
  have := tower (hj u) al cs
  have hw : algebraMap (Polynomial (NormalClosureIntegers (t.U.pr u).K)) R .X = pt (t.fr _ S) g (.X (t.fr _ S).w) := by rw [al, alg_X]
  obtain ⟨P, hi, lo⟩ := Piece.exists_jet (t.U.pr u).K (t.U.s u) t.𝒱 (m + 1)
  have two := D.two_le
  obtain ⟨a, ra, sh⟩ := (critical_top t on hθ).shows deep cs t.toTie.V.gap (.crit _ _ _ _ (by omega)) le_rfl (fun _ => LocalMonoidModule.isAct_of _ _ _ (Crit.isAct two_lt)) (hj u) al flat P
    (fun f => (lo _).2 ⟨f, rfl⟩) fun R _ a z => acts_jet P _ _ hi lo z
  clear on
  have cr := (t.hasUnramifiedWeights_of_le_ker rel).isCrys u (t.U.s u) dual
  generalize ho : (inP (t.U.pr u) == dual) = o at cr
  obtain ⟨k, hp⟩ := norm_p (t.U.unif u)
  refine ⟨a, _, (par (t.U.s u) t.𝒱 o).hiIn R, ra, isCont_hiIn, fun w h => ⟨0, (sub_eq_zero.2 (cr.det hp w h)).trans (mul_zero _).symm⟩, fun T le 𝒯 π at_ x fit η tw z hz => ?_⟩
  replace sh := sh hs.symm ho.symm kind sys le (fun c _ _ => (c.exists_terms (MC.Th.fixedField t.𝔫)).imp fun _ h => ⟨h, trivial⟩) at_
  obtain ⟨f, c, z⟩ := (sh (cond o (Fin.rev (.last _ - 1)) (0 - 1)) _ (by cases o <;> simp) (.inl rfl)).final (Piece.isSub (par _ _ _) P) (t.U.unif u) ⟨_, hw ▸ (exists_flat flat).1⟩
    (ptW (hj u) al fit) cr (cr.det hp) tw hz
  have big := big_le (P := par (t.U.s u) t.𝒱 o)
  rw [tw.smul] at c
  rw [hs, ← t.par_weights_eq_of_standardTie (t.U.s u) o]
  refine ⟨f, c, fun hd i ne χ δ hδ ⟨m, big, neg, eq⟩ => ?_, fun R' _ _ _ _ j _ z2 h0 x' r e => continues_map big c j z2 (hw ▸ h0) r e
    fun a => by rw [al, alg_C, fit]; exact congrArg _ (hj u a)⟩
  obtain rfl : o = true := by simp [← ho, hd]
  refine z i (sh i (i.rev + 1) (add_sub_cancel_right i.rev 1) (.inr (.inl ⟨?_, Fin.last_eq_zero_iff.not.2 (by omega)⟩))) χ m big ?_ fun w => by rw [← eq, hδ]
  · rwa [← Fin.last_add_one, Ne, add_left_inj, Fin.rev_eq_iff, Fin.rev_last]
  · rw [InRange, if_pos ⟨rfl, by omega⟩]; exact (neg · · 0)

theorem critical {Q : Type} [CommRing Q] [Algebra R Q] [IsFractionRing R Q] [IsLocalRing Q] [IsArtinianRing Q] {m : ℕ}
    (flat : ∀ a : Q, g (RankInduction₂.uT _ _ _).w ^ m • a = 0 ↔ ∃ b, a = g (RankInduction₂.uT _ _ _).w • b) {word val}
    (on : (𝔱.fr _ S).CutsOutRankOneEigenmodule (𝔱.crit _ 0 S) ((algebraMap R Q).comp g) word val) (hθ : ∀ T, algebraMap R Q (θ T) = θ 1 • val T)
    {𝔬 : MC.FieldChoices 𝔨 𝔱.𝔫} {𝔷} (kind : IsKind 𝔬 dual 𝔷) (sys : 𝔷.IsSys _ θ Θ) (hv : D.B.place v.emb ∈ D.V) (hs : 𝔨.s = inP v) :
    ∃ (a : R) (ω : Rˣ) (φ : GL (Fin D.N) v.K → R), IsRegular a ∧ EF.Op.IsCont (maximalIdeal R) φ ∧
      (∀ w, (Blk.recip w).val = p → g (RankInduction₂.uT _ _ _).w ∣ ω - ∏ i, chars (𝔱.fr _ S) g v dual i (Blk.weilToGalois w)) ∧
      ∀ T ≥ 𝔷.X ⊔ S, ∀ (𝒯 : Torus v.K) π, 𝒯.IsGlobalTwistAt T π → ∀ x : BanachAlgebraPoint p R C, x.Fits g e →
        ∃ f, 𝒯.Continues (𝔬.M v) 𝔨.s (bound D.h) φ ω (a • push _ π (Θ T)) x f ∧
          (dual = inP v → ∀ i ≠ 0, ∀ χ, 𝒯.Collides 𝔨.s D.h (D.h i) (chars (𝔱.fr _ S) g v dual i) x χ → f χ = 0) ∧
          ∀ (R' : Type) [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R'] (j : R →+* R') [IsLocalHom j],
            (∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) → j (g (RankInduction₂.uT _ _ _).w) = 0 → ∀ (x' : BanachAlgebraPoint p R' C) (r : x.A →A[C] x'.A),
            (∀ b, r (x.ι b) = x'.ι (MC.𝕆.map j b)) →
            𝒯.Continues (𝔬.M v) 𝔨.s (bound D.h) (ref R' D.h) (ω.map j) (MC.measureRingMap j (a • push _ π (Θ T))) x' (r ∘ f) := open Find in by
  obtain ⟨a, ω, φ, ra, ct, hω, k⟩ := critical_tw C deep 𝔱 cs hj rel flat on hθ kind sys hv hs
  refine ⟨a, ω, φ, ra, ct, hω, fun T le 𝒯 π at_ x fit => (k T le 𝒯 π at_ x fit 1 isTw_one _ (exists_p v.K).choose_spec).imp fun f h => ?_⟩
  simp only [MonoidHom.one_apply, one_pow, mul_one, tw_one, Units.val_one, one_mul] at h
  exact ⟨h.1, fun d i n χ => h.2.1 d i n χ _ fun _ => rfl, h.2.2⟩

end ArtinAllFields.EF.An
