import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.SmoothOverTorus
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Fr IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W O Q k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing O] [IsCoef p O] [CommRing Q]
  [Field k] {𝔣 : RankInduction₂.Frame W n S} (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {𝔭 𝔷 : Ideal (𝒰 (OO W) D.K n)}

theorem sol_rel [IsCNL Q] (u : 𝒰 (OO W) D.K n →+* Q) [l : IsLocalHom u] (h : sols _ n S ≤ RingHom.ker u) : rel₀ _ n S ≤ RingHom.ker (u.comp (data (OO W) D.K n).toRingHom) := by
  let := (u.comp (algebraMap (OO W) _)).toAlgebra
  let u' : _ →ₐ[OO W] Q := ⟨u, fun _ => rfl⟩
  have : IsLocalHom u' := ⟨l.1⟩
  exact (sol_dat u' h).2

instance local_data : IsLocalHom (data (OO W) D.K n).toRingHom := ⟨(Ser.isLocalHom_ser (data (OO W) D.K n)).1⟩

theorem numbers_iff [Nontrivial Q] {g : 𝕋 (OO W) D.K n →+* Q} (r : rel₀ _ n S ≤ RingHom.ker g) {δ : Fin (n + 1) → S.H →* Qˣ} (sm : ∀ i a, ¬ IsUnit ((δ i a).1 - 1)) :
    Purity₃.Numbers S ((uT _ _ n).map g) δ ↔ (∀ (v : WildPrime D.K) (a : Dec v.1) i, δ i (S.loc v.1.place a.1) = g.comp 𝔣.ι (Fr.const _ (𝔣.y.δ i (S.loc v.1.place a.1)).1)) ∧
      Datum.Numbered { 𝔣.y.map ((g.comp 𝔣.ι).comp (Fr.const _)) with δ } := by
  have w (v a i) := (RingHom.sub_mem_ker_iff g).1 (r (𝔣.δ v a i))
  have s (v) := funext fun i => (congrArg g (𝔣.s v i)).trans (NumberedRoots.map_auxCoefficient g (NumberedRoots.qOf ((uT _ _ n).a ⟨v.1.1, v.2⟩)) i)
  simp only [NumberedRoots.map_qOf] at s
  have t (v : Sh.Tame S) (i) := congrArg (fun a : Fin (n + 1) → Q => 1 + (RankInduction₂.poly a).eval ((δ i v.φ).1 - 1)) (funext fun j => congrArg g (𝔣.η v j))
  exact ⟨fun h => ⟨fun v a i => (h.wild v a i).trans (w v a i).symm, fun v => (s v).trans ((congrArg (NumberedRoots.sP n) (h.roots ⟨v.1.1, v.2⟩ v.1.2)).trans (NumberedRoots.sP_rt_eq_esym _)),
      fun v i => (h.chart ⟨v.1.1, v.2⟩ v.1.2 i).trans (t v i).symm⟩,
    fun h => ⟨sm, fun v a i => (h.1 v a i).trans (w v a i), fun v m => NumberedRoots.eq_of_sP_eq_of_isMonicOfDegree (NumberedRoots.monic_qOf _) (NumberedRoots.isMonicOfDegree_rt _) ((s ⟨⟨v.1, m⟩, v.2⟩).symm.trans ((h.2.s _).trans (NumberedRoots.sP_rt_eq_esym _).symm)),
      fun v m i => (h.2.τ ⟨⟨v.1, m⟩, v.2⟩ i).trans (t _ i)⟩⟩

structure Lies (u : 𝒰 (OO W) D.K n →+* Q) (ψ : Fin (n + 1) → S.H →* Qˣ) (f : OO ν.Λ →+* Q) : Prop where
  ov : f.comp ν.oo = (u.comp (data (OO W) D.K n).toRingHom).comp 𝔣.ι
  chr : ∀ i a, f (Fr.const _ (ν.y.δ i a).1) = ψ i a

theorem exists_lies [IsCNL Q] (dp : S.IsDeep) {u : 𝒰 (OO W) D.K n →+* Q} [IsLocalHom u] (s : sols _ n S ≤ RingHom.ker u) {ψ}
    (h : Purity₃.Numbers S ((uT _ _ n).map (u.comp (data (OO W) D.K n).toRingHom)) ψ) : ∃ f : _ →+* Q, IsLocalHom f ∧ Lies ν u ψ f := by
  have := (numbers_iff (𝔣 := 𝔣) (sol_rel u s) h.small).1 h
  obtain ⟨f, l, e, -⟩ := ν.point dp _ h.small this.1 this.2
  exact ⟨f, l, e.1, e.2⟩

theorem exists_quot [𝔭.IsPrime] (h : sols _ n S ≤ 𝔭) : ∃ (Q : Type) (_ : CommRing Q) (_ : IsCNL Q) (_ : IsDomain Q) (u : 𝒰 (OO W) D.K n →+* Q),
    IsLocalHom u ∧ Surjective u ∧ RingHom.ker u = 𝔭 :=
  ⟨_, _, isCNL_quotient_of_sols_le h, inferInstance, Ideal.Quotient.mk 𝔭, .of_surjective _ Quot.mk_surjective, Quot.mk_surjective, Ideal.mk_ker⟩

theorem interior_of [𝔭.IsPrime] (s : sols _ n S ≤ 𝔭) (h : Purity₃.Interior S (RankInduction₂.hecke 𝔭)) (q : OO ν.Λ →+* k) (le : ∀ a, q (ν.oo a) = 0 → 𝔣.ι a ∈ RankInduction₂.hecke 𝔭)
    {x : StageRingProduct (TruncatedStageRing ν.Λ) →+* k} (hx : x = q.comp (Sh.lim _)) : S.IsInterior fun a : S.Tor (n + 1) => ∏ i, (ν.y.st.map x).δ i (a i) := by
  obtain ⟨Q, _, _, _, u, _, -, rfl⟩ := exists_quot s
  obtain ⟨B, _, _, _, j, f, _, inj, e, z⟩ := exists_over ν.oo ν.finite_flat.2.1 ((u.comp (data (OO W) D.K n).toRingHom).comp 𝔣.ι) q le
  have ov : ((j.comp u).comp (data (OO W) D.K n).toRingHom).comp 𝔣.ι = f.comp ν.oo := (RingHom.ext e).symm
  have := local_over _ ν.finite_flat.2.1 f (by rw [← ov]; infer_instance)
  have ker := RingHom.ker_comp_of_injective u inj
  have sm (i a) : ¬ IsUnit (((ν.y.map (f.comp (Fr.const _))).δ i a).1 - 1) := fun un => ν.small.δ i a (.of_map (f.comp (Fr.const _)) _ (by rwa [map_sub, map_one]))
  refine fun I c => h B _ _ inferInstance (Ideal.comap_mono ker.le) ((numbers_iff (𝔣 := 𝔣) (sol_rel (j.comp u) (s.trans ker.ge)) sm).2 ?_) I ⟨c.1, fun a m => ?_⟩
  · rw [ov, show (f.comp ν.oo).comp (Fr.const _) = (f.comp (Fr.const _)).comp (algebraMap 𝔣.Λ ν.Λ) from RingHom.ext fun a => by simp only [RingHom.comp_apply, ν.oo_const_eq_const_algebraMap]]
    refine ⟨fun v a i => by rw [RingHom.comp_apply, ν.oo_const_eq_const_algebraMap, ← ν.δ_wild (NumberedRoots.wildProjection_loc v _)]; rfl, ?_⟩
    generalize f.comp (Fr.const _) = g
    have := NumberedRoots.same_map ν.same g
    exact cast (congrArg₂ (fun η s => Datum.Numbered ⟨(ν.y.map g).δ, η, s⟩) this.η this.s) (ChartCharacters.numbered_map ν.nb g)
  · have v (i a) : ((ν.y.st.map x).δ i a).1 = q (Fr.const _ (ν.y.δ i a).1) := by rw [← NumberedRoots.lim_const, ← q.comp_apply, ← hx]; rfl
    have := z (∏ i, Fr.const _ (ν.y.δ i (S.torusElementOfFamily I a i)).1 - 1)
    simp only [map_sub, map_one, sub_eq_zero, map_prod, ← v] at this
    exact Units.ext ((Units.coe_prod ..).trans (this ((Units.coe_prod ..).symm.trans (congrArg Units.val (c.2 a m)))))

variable (S 𝔷) in
def Apart : Prop := ∀ v : Sh.Tame S, Pairwise fun i k => ((uS (OO W) D.K n).x (frob v.1.1)).y i i - ((uS (OO W) D.K n).x (frob v.1.1)).y k k ∉ 𝔷

def IsDiag (u : 𝒰 (OO W) D.K n →+* Q) (ψ : Fin (n + 1) → S.H →* Qˣ) : Prop := ∀ g h, S.toCl g = S.art h → ∀ i, ψ i h = u (((uS _ D.K n).x g).y i i)

variable {ν} {u : 𝒰 (OO W) D.K n →+* Q} {ψ : Fin (n + 1) → S.H →* Qˣ} {f : OO ν.Λ →+* Q}

theorem Lies.disc [IsDomain Q] (h : Lies ν u ψ f) (d : IsDiag u ψ) (ap : Apart S (RingHom.ker u)) : f (Fr.const _ ν.y.disc) ≠ 0 := by
  have (v : Sh.Tame S) := d (frob v.1.1) v.φ (S.artin_loc (S.mem_primes.1 v.1.2) _ (frob_mem _)).symm
  simp only [Datum.disc, Sh.disc, map_prod, map_sub, h.chr, this, Finset.prod_ne_zero_iff]
  exact fun v _ i m z => ap v (Finset.mem_offDiag.1 m).2.2 ((u.map_sub ..).trans z)

variable {δ : ArtinAllFields.Pt O (S.Tor (n + 1)) (OO ν.Λ)} (hδ : ∀ i a, δ (Iwasawa.of O (S.emb i a)) = Fr.const _ (ν.y.δ i a).1)
include hδ

theorem Lies.characters_map_eq_of_lies (h : Lies ν u ψ f) : torusPointCharacters (δ.map f) = ψ := by ext i a; rw [← h.chr, ← hδ]; rfl

theorem hasCoords (dp : S.IsDeep) : HasCoords p (OO W) (fun a => (δ.chr a).1) (ν.oo (Fr.const _ (.X 𝔣.w))) (Fr.const _ ν.y.disc) := by
  obtain ⟨s, -, -, -, w, x, et⟩ := ν.coords
  refine ⟨_, s, 𝔣.w, fun k => S.emb (Purity₃.NumberedSplittingAlgebra.torusElementOf S (𝔣.var k)).1 (Purity₃.NumberedSplittingAlgebra.torusElementOf S (𝔣.var k)).2, w, fun k n => (δ.coe_chr _).trans ((hδ ..).trans (x k n).symm), fun K c t g a => ?_, @et⟩
  rw [← Finset.univ_prod_mulSingle a]
  exact prod_mem fun i _ => Purity₃.NumberedSplittingAlgebra.gens 𝔣 dp i (K.comap (S.emb i).toMonoidHom) (c.preimage (S.emb i).2) (fun a h => t _ (MonoidHom.isOfFinOrder _ h))
    (fun k a n e => by have := g k n; simp only [e] at this; exact this) (a i)

variable (δ) in
def IsSer (μ : S.𝔸 O (n + 1)) (φ : 𝒰 (OO W) D.K n) : Prop :=
  ∀ {Q : Type} [CommRing Q] [IsCNL Q] {u : _ →+* Q} [IsLocalHom u] {ψ f}, Lies ν u ψ f → IsDiag u ψ → f (δ μ) = u φ

omit hδ in
open Iwasawa in
theorem tor_series {A : Type} [CommRing A] [IsScal p A] (ι : O →+* A) (μ : S.𝔸 O (n + 1)) : ∃ φ, ∀ {Q : Type} [CommRing Q] [IsCNL Q] (u : 𝒰 A D.K n →+* Q) [IsLocalHom u]
    (x : ArtinAllFields.Pt O (S.Tor (n + 1)) Q), (∀ c, x (algebraMap O _ c) = u (algebraMap A _ (ι c))) → (∀ i a, torusPointCharacters x i a = u (((uS A D.K n).x (elt a)).y i i)) → x μ = u (toRep A D.K n φ) := by
  have dec (μ : S.𝔸 O (n + 1)) : μ - algebraMap O _ (aug O _ μ) ∈ RingHom.ker (aug O _) := by simp
  obtain ⟨t, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (augIdeal O (Set.univ : Set (S.Tor (n + 1)))))
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 le
  obtain ⟨φ, h⟩ := exists_series (s := s) ι (residue_surjective.forall.2 fun μ : S.𝔸 O (n + 1) => ⟨aug O _ μ, Ideal.Quotient.eq.2 (by simp [Iwasawa.isUnit_iff])⟩)
    (fun a => of O a - 1) (by simp [Iwasawa.isUnit_iff]) (fun μ m => by
      rw [← add_sub_cancel (algebraMap O _ (aug O _ μ)) μ, ← Finset.coe_image]
      exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ (fun u => m (by rwa [Iwasawa.isUnit_iff]))) (e.le (ker_aug.le (dec μ))))
    (fun a => ∏ i, (1 + Ser.X A (elt (a i), ElementCoordinate.y i i)) - 1) (fun a => (residue_eq_zero_iff _).1 (by simp [(residue_eq_zero_iff _).2 (Ser.X_mem _)])) μ
  refine ⟨φ, fun u _ x a b => h _ (u.comp (toRep A D.K n).toRingHom) x ⟨fun _ k => .of_map (toRep A D.K n) _ (.of_map u _ k)⟩ (by simpa) fun g => ?_⟩
  simp [← x.coe_chr, chr_eq, b, toRep, Ser.ev_X fun _ => Ser.X_mem _, uS, RankInduction₂.Sol.of, ElementCoordinate.of]

omit hδ in
include S in
theorem coef_const {A σ : Type} [CommRing A] [IsScal p A] [Finite σ] (j : O →+* MvPowerSeries σ A) : ∃ ι : O →+* A, ∀ c, j c = .C (ι c) := ⟨MvPowerSeries.constantCoeff.comp j, fun c => by
  simpa using RingHom.congr_fun (ArtinAllFields.Pt.ext_of_sub_mem (x := j.comp (Iwasawa.aug O S.H).toRingHom)
    (y := (MvPowerSeries.C.comp (MvPowerSeries.constantCoeff.comp j)).comp (Iwasawa.aug O S.H).toRingHom) _ (NumberedRoots.p_of (W := A) MvPowerSeries.C)
    (by simp [MvPowerSeries.isUnit_iff_constantCoeff]) (MonoidHom.ext fun a => Units.ext (by simp [ArtinAllFields.Pt.coe_chr]))) (algebraMap O _ c)⟩

theorem exists_isSer (μ) : ∃ φ, IsSer δ μ (toRep _ D.K n φ) := by
  obtain ⟨e₀, e, hC, -, -, sub⟩ := ν.exists_discs
  obtain ⟨ι, hι⟩ := coef_const (S := S) (e.symm.toRingHom.comp (RingHom.comp δ (algebraMap O _)))
  obtain ⟨φ, h⟩ := tor_series ι μ
  refine ⟨φ, @fun Q _ _ u _ ψ f l d => h u (δ.map f) (fun c => ?_) fun i a => by rw [l.characters_map_eq_of_lies hδ]; exact d _ _ (exists_toCl_eq_artin a).choose_spec i⟩
  obtain ⟨w, hw⟩ := ArtinAllFields.EF.Sh.Tot.ultralimit_surjective (A := W) (ι c)
  rw [δ.map_apply, show δ (algebraMap O _ c) = _ from e.symm_apply_eq.1 (hι c), sub.c, ← (data _ D.K n).commutes, ← hw, ← 𝔣.scalar, Function.comp_def, ← hC]
  exact RingHom.congr_fun l.ov _

end ArtinAllFields.EF.Sh.AutomorphicLocus
