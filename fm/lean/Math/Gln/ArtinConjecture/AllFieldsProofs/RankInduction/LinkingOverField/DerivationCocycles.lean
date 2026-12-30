import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.BoundedDerivations
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.TangentSplitting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.BaseModule
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DualNumberPoints.DualNumberMaps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TangentFromCocycle.CommutingMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

abbrev toK (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime] : (𝒰 O D.K n ⧸ 𝔶) →ₐ[O] Kap 𝔶 :=
  IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)

section
variable {R : Type} [CommRing R] {m : ℕ}
def dl (a b : R) : DualNumber R := TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

def elD (a b : El m R) : El m (DualNumber R) :=
  ⟨Matrix.of fun i l => dl (a.y i l) (b.y i l), fun j => dl (a.e j) (b.e j)⟩

def dualSolution (P T : Sol D.K m R) : Sol D.K m (DualNumber R) where
  w := dl P.w T.w
  δ v g i := dl (P.δ v g i) (T.δ v g i)
  t j := dl (P.t j) (T.t j)
  c v g := elD (P.c v g) (T.c v g)
  x g := elD (P.x g) (T.x g)
  η v i := dl (P.η v i) (T.η v i)
  j v := elD (P.j v) (T.j v)

def zeroTan (P : Sol D.K m R) : Sol D.K m R := P.map fun _ => 0

structure IsTanSol (A : Type) [CommRing A] [Algebra A R] (S : D.K.Lev) (P T : Sol D.K m R) : Prop where
  w : T.w = 0
  δ : ∀ v g i, T.δ v g i = 0
  t : ∀ j, T.t j = 0
  c : ∀ v g, (T.c v g).y = 0 ∧ (T.c v g).e = 0
  one : (dualSolution P T).x 1 = 1
  mul : ∀ g h, (dualSolution P T).x (g * h) = groupLaw₂ (dualSolution P T).t ((dualSolution P T).x g) ((dualSolution P T).x h)
  cont : ∀ a : ElementCoordinate m, IsCont A (fun g : D.K.G => ElementCoordinate.val (P.x g) a) ∧ IsCont A fun g : D.K.G => ElementCoordinate.val (T.x g) a
  unr : ∀ g ∈ inertiaOff D.K.G S.set, (dualSolution P T).x g = 1
  chart : ∀ v : TamePrime D.K, ((dualSolution P T).x (tau v.1)).y = 1 + orderPolyShift (dualSolution P T).t ((dualSolution P T).η v) ((dualSolution P T).x (frob v.1)).y
  η_zero : ∀ v : TamePrime D.K, v.1 ∉ S.primes → T.η v = 0
  frame : ∀ (v : WildPrime D.K) (g : Dec v.1),
    groupLaw₂ (dualSolution P T).t ((dualSolution P T).x g) ((dualSolution P T).j v) = groupLaw₂ (dualSolution P T).t ((dualSolution P T).j v) ((dualSolution P T).c v g)

def solAlg (P : Sol D.K m R) (g : D.K.G) : MatrixVectorAlgebra m R :=
  MatrixVectorAlgebra.mk (P.x g).y fun j => (P.x g).e j * tail j (P.x g⁻¹).y

def tanAlg (P T : Sol D.K m R) (g : D.K.G) : MatrixVectorAlgebra m R := MatrixVectorAlgebra.map TrivSqZeroExt.snd (solAlg (dualSolution P T) g)

def tangentCocycle (P T : Sol D.K m R) (g : D.K.G) : MatrixVectorAlgebra m R := tanAlg P T g * Ring.inverse (solAlg P g)


def Bdd {A : Type} [CommRing A] [Algebra A R] (N : Submodule A R) (T : Sol D.K m R) : Prop := ∀ a, T.co a ∈ N
end

theorem tanSol_of_tan [𝔶.IsPrime] [CA.IsCNL (𝒰 O D.K n ⧸ 𝔶)] {m : ℕ} (φ : 𝒰 O D.K m →ₐ[O] (𝒰 O D.K n ⧸ 𝔶)) [IsLocalHom φ] (S : D.K.Lev)
    (hφ : ∀ r ∈ sols O m S, φ r = 0) {d : 𝒰 O D.K m →ₗ[O] Kap 𝔶}
    (hd : d ∈ Tan ((toK 𝔶).comp φ) (sols O m S ∪ Set.range (toLoc O D.K m)))
    {N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)} (hN : N.FG) (hdN : ∀ r, d r ∈ N) :
    IsTanSol (𝒰 O D.K n ⧸ 𝔶) S ((uS O D.K m).map ((toK 𝔶).comp φ)) ((uS O D.K m).map d) := by
  classical
  have d1 : d 1 = 0 := by have := SerAux.tan_const hd 1; rwa [map_one] at this
  have hloc : ∀ a : LCo D.K m, d (Ser.X O (SCo.loc a)) = 0 := fun a => hd.2 _ (Or.inr ⟨Ser.X O a, toLoc_X a⟩)
  set Λ := dnHom ((toK 𝔶).comp φ) d hd.1 with hΛdef
  have hΛ : ∀ r ∈ sols O m S, Λ r = 0 := fun r hr => by
    ext
    · simp only [hΛdef, dnHom_fst, AlgHom.comp_apply, hφ r hr, map_zero, TrivSqZeroExt.fst_zero]
    · simp only [hΛdef, dnHom_snd, hd.2 r (Or.inl hr), TrivSqZeroExt.snd_zero]
  have hsolD : dualSolution ((uS O D.K m).map ((toK 𝔶).comp φ)) ((uS O D.K m).map d) = (uS O D.K m).map Λ := rfl
  obtain ⟨h1, hmul, hunr, hch, hη, hfr⟩ := frame_equations_of_vanishing S Λ hΛ
  have hP : IsSol S ((uS O D.K m).map φ) := (sols_le_ker φ).1 fun r hr => hφ r hr
  refine ⟨hloc (LCo.par PCo.w), fun v g i => ?_, fun j => hloc (LCo.t j), fun v g => ⟨?_, ?_⟩, by rw [hsolD]; exact h1,
    by rw [hsolD]; exact hmul, fun a => ⟨?_, cont_tan φ S hφ hd hN hdN a⟩, by rw [hsolD]; exact hunr,
    by rw [hsolD]; exact hch, fun v hv => ?_, by rw [hsolD]; exact hfr⟩
  · show d (1 + Ser.X O (SCo.loc (LCo.par (PCo.δ v g i)))) = 0
    rw [map_add, d1, hloc, add_zero]
  · ext i k
    show d ((1 + Matrix.of fun i k => Ser.X O (SCo.loc (LCo.c v g (ElementCoordinate.y i k)))) i k) = 0
    rw [Matrix.add_apply, map_add, Matrix.of_apply, hloc, add_zero, Matrix.one_apply]
    split_ifs
    · exact d1
    · exact map_zero d
  · funext j; exact hloc (LCo.c v g (ElementCoordinate.e j))
  · have h := (hP.rep.cont a).map (Algebra.linearMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
    have e : (fun g : D.K.G => ElementCoordinate.val (((uS O D.K m).map ((toK 𝔶).comp φ)).x g) a) =
        fun g => Algebra.linearMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (ElementCoordinate.val (((uS O D.K m).map φ).x g) a) := by
      funext g
      rcases a with ⟨i, k⟩ | j
      · simp only [ElementCoordinate.val, Sol.map_x, El.map_y, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply,
          Algebra.linearMap_apply, AlgHom.comp_apply, map_sub]
        split_ifs <;> simp
      · simp only [ElementCoordinate.val, Sol.map_x, El.map_e, Function.comp_apply, Algebra.linearMap_apply, AlgHom.comp_apply]
        rfl
    rw [e]; exact h
  · have := congrArg (fun f => TrivSqZeroExt.snd ∘ f) (hη v hv)
    funext i
    have e := congrFun this i
    simp only [Function.comp_apply, Sol.map_η, hΛdef, dnHom_snd, Pi.zero_apply, TrivSqZeroExt.snd_zero] at e
    exact e

theorem exists_tan_of_tanSol [𝔶.IsPrime] [CA.IsCNL (𝒰 O D.K n ⧸ 𝔶)] {m : ℕ} (φ : 𝒰 O D.K m →ₐ[O] (𝒰 O D.K n ⧸ 𝔶)) [IsLocalHom φ] (S : D.K.Lev)
    (hφ : ∀ r ∈ sols O m S, φ r = 0) {T : Sol D.K m (Kap 𝔶)}
    (hT : IsTanSol (𝒰 O D.K n ⧸ 𝔶) S ((uS O D.K m).map ((toK 𝔶).comp φ)) T)
    {N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)} (hN : N.FG) (hTN : Bdd N T) :
    ∃ d ∈ Tan ((toK 𝔶).comp φ) (sols O m S ∪ Set.range (toLoc O D.K m)), (uS O D.K m).map d = T ∧ ∃ N' : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶), N'.FG ∧ ∀ r, d r ∈ N' := by
  classical
  have := local_alg_quot (O := O) (D := D) (n := n) (𝔶 := 𝔶)
  have : AnalyticLocalRing O (𝒰 O D.K n ⧸ 𝔶) := AnalyticLocalRing.of_isCNL
  have hLR : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have hNR : IsNoetherianRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isNoetherianRing
  have inj := IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)
  have hZ' : (uS O D.K m).map (fun _ => (0 : Kap 𝔶)) =
      ((uS O D.K m).map (fun _ => (0 : 𝒰 O D.K n ⧸ 𝔶))).map (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := by
    rw [show (fun _ : 𝒰 O D.K m => (0 : Kap 𝔶)) = (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) ∘ (fun _ => (0 : 𝒰 O D.K n ⧸ 𝔶)) from
      funext fun _ => (map_zero _).symm]
    rfl
  have hZ1 : ∀ a, ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co a ∈ Submodule.span (𝒰 O D.K n ⧸ 𝔶) {(1 : Kap 𝔶)} := fun a => by
    rw [hZ', Rep.sol_co_map]
    exact Submodule.mem_span_singleton.2 ⟨_, (Algebra.algebraMap_eq_smul_one _).symm⟩
  have hmem : ∀ a, T.co a - ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co a ∈ N ⊔ Submodule.span (𝒰 O D.K n ⧸ 𝔶) {(1 : Kap 𝔶)} :=
    fun a => sub_mem (Submodule.mem_sup_left (hTN a)) (Submodule.mem_sup_right (hZ1 a))
  obtain ⟨u, hu0, hu⟩ := exists_den (hN.sup (Submodule.fg_span_singleton (1 : Kap 𝔶)))
  choose t ht using fun a => hu _ (hmem a)
  obtain ⟨E, hE, hEX⟩ := Ser.exists_tan φ t
  have hu' : algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) u ≠ 0 := fun h0 => hu0 (inj (by rw [h0, map_zero]))
  set w : Kap 𝔶 := (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) u)⁻¹ with hw
  let d : 𝒰 O D.K m →ₗ[O] Kap 𝔶 := (LinearMap.mulLeft O w).comp ((toK 𝔶).toLinearMap.comp E)
  have hd : ∀ r, d r = w * algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (E r) := fun r => rfl
  have hdX : ∀ a, d (Ser.X O a) = T.co a - ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co a := fun a => by
    rw [hd, hEX, ht, Algebra.smul_def, ← mul_assoc, hw, inv_mul_cancel₀ hu', one_mul]
  have hdDer : ∀ a b, d (a * b) = (toK 𝔶).comp φ a * d b + (toK 𝔶).comp φ b * d a := fun a b => by
    rw [hd, hd, hd, hE.1 a b, map_add, map_mul, map_mul]
    simp only [AlgHom.comp_apply, toK, IsScalarTower.coe_toAlgHom']
    ring
  have hd1 : d 1 = 0 := by
    have h := hdDer 1 1
    rw [mul_one, show ((toK 𝔶).comp φ) 1 = 1 from map_one _, one_mul] at h
    simpa using h
  have hmap : (uS O D.K m).map d = T := sol_ext_co fun a => by
    rw [co_map_lin d (map_add d) hd1 (map_zero d), hdX, sub_add_cancel]
  have hTZ : ∀ a : LCo D.K m, T.co (SCo.loc a) = ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co (SCo.loc a) := by
    intro a
    rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩
    · simp [Sol.co, Loc.co, Par.co, hT.w, Sol.map, Loc.map, Par.map]
    · simp [Sol.co, Loc.co, Par.co, hT.δ, Sol.map, Loc.map, Par.map]
    · simp [Sol.co, Loc.co, hT.t, Sol.map, Loc.map]
    · simp [Sol.co, Loc.co, ElementCoordinate.val, (hT.c v g).1, Sol.map, Loc.map, El.map]
    · simp [Sol.co, Loc.co, ElementCoordinate.val, (hT.c v g).2, Sol.map, Loc.map, El.map]
  have hloc0 : ∀ a : LCo D.K m, t (SCo.loc a) = 0 := fun a => inj (by rw [ht, map_zero, hTZ a, sub_self, smul_zero])
  have hEloc : ∀ ℓ, E (toLoc O D.K m ℓ) = 0 := by
    have : IsLocalHom (φ.comp (toLoc O D.K m)) := Rep.local_comp φ (toLoc O D.K m)
    have h := SerAux.tan_comp hE (toLoc O D.K m)
    intro ℓ
    have := Ser.tan_mem (φ.comp (toLoc O D.K m)) h (I := ⊥) (fun i => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toLoc_X, hEX, hloc0, Submodule.zero_mem]) ℓ
    simpa using this
  have : IsCNL (DualNumber (𝒰 O D.K n ⧸ 𝔶)) := FlaggedLoci.isCNL_dualNumber
  obtain ⟨F, hFl, hF1, hF2⟩ := FlaggedLoci.exists_dual hE
  have hP0 : IsSol S ((uS O D.K m).map φ) := (sols_le_ker φ).1 fun r hr => hφ r hr
  have hιinj := ArtinAllFieldsProofs.PointsAsAlgebraElements.dnMap_injective inj (inv_ne_zero hu')
  have hsolD : dualSolution ((uS O D.K m).map ((toK 𝔶).comp φ)) ((uS O D.K m).map d) =
      (uS O D.K m).map (dnHom ((toK 𝔶).comp φ) d hdDer) := rfl
  have hQι : ((uS O D.K m).map F).map (ArtinAllFieldsProofs.PointsAsAlgebraElements.dnMap (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) w) =
      dualSolution ((uS O D.K m).map ((toK 𝔶).comp φ)) T := by
    rw [← hmap, hsolD]
    show (uS O D.K m).map (⇑(ArtinAllFieldsProofs.PointsAsAlgebraElements.dnMap (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) w) ∘ ⇑F) = _
    congr 1
    funext r
    ext
    · rw [Function.comp_apply, ArtinAllFieldsProofs.PointsAsAlgebraElements.dnMap_fst, hF1, dnHom_fst]; rfl
    · rw [Function.comp_apply, ArtinAllFieldsProofs.PointsAsAlgebraElements.dnMap_snd, hF2, dnHom_snd, hd]
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (uS O D.K m).map F := ⟨_, rfl⟩
  rw [← hQdef] at hQι
  have hQco : ∀ a, Q.co a = F (Ser.X O a) := fun a => by rw [hQdef, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]
  have hinl := ArtinAllFieldsProofs.PointsAsAlgebraElements.isLocalHom_inl (A := 𝒰 O D.K n ⧸ 𝔶)
  have hP1 := hP0.map (TrivSqZeroExt.inlHom (𝒰 O D.K n ⧸ 𝔶) (𝒰 O D.K n ⧸ 𝔶))
  have hQloc : Q.toLoc = (((uS O D.K m).map φ).map (TrivSqZeroExt.inlHom (𝒰 O D.K n ⧸ 𝔶) (𝒰 O D.K n ⧸ 𝔶))).toLoc := by
    rw [← Rep.loc_of_co Q.toLoc, ← Rep.loc_of_co (((uS O D.K m).map φ).map _).toLoc]
    congr 1
    funext a
    show Q.co (SCo.loc a) = (((uS O D.K m).map φ).map (TrivSqZeroExt.inlHom (𝒰 O D.K n ⧸ 𝔶) (𝒰 O D.K n ⧸ 𝔶))).co (SCo.loc a)
    rw [hQco, Rep.sol_co_map, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]
    ext
    · simp [hF1]
    · simp [hF2, hEX, hloc0]
  have h1 := hT.one
  have hm := hT.mul
  have hTu := hT.unr
  have hch := hT.chart
  have hfr := hT.frame
  rw [← hQι] at h1 hm hTu hch hfr
  have hcont : ∀ a, IsCont (DualNumber (𝒰 O D.K n ⧸ 𝔶)) fun g => ElementCoordinate.val (Q.x g) a := fun a => by
    have hφc : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => φ (Ser.X O (SCo.x g a)) :=
      (hP0.rep.cont a).congr fun g => by
        show ((uS O D.K m).map φ).co (SCo.x g a) = _
        rw [Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]
    have hZc : ∀ g : D.K.G, ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co (SCo.x g a) =
        ((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co (SCo.x 1 a) := fun g => by
      rcases a with ⟨i, k⟩ | j <;> simp only [Sol.co, Sol.map, ElementCoordinate.val, El.map, Matrix.sub_apply, Matrix.map_apply, Function.comp_apply]
    have htc : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => t (SCo.x g a) := by
      refine IsCont.of_injective (Algebra.linearMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) inj ?_
      have h0 := ((hT.cont a).2.sub (IsCont.const (((uS O D.K m).map (fun _ => (0 : Kap 𝔶))).co (SCo.x 1 a)))).const_smul u
      refine h0.congr fun g => ?_
      rw [Algebra.linearMap_apply, ht, hZc g]
      rfl
    refine (ArtinAllFieldsProofs.PointsAsAlgebraElements.isCont_dual hφc htc).congr fun g => ?_
    show _ = Q.co (SCo.x g a)
    rw [hQco]
    ext
    · simp [hF1]
    · simp [hF2, hEX]
  have hQ : IsSol S Q := ArtinAllFieldsProofs.PointsAsAlgebraElements.isSol_of_map hιinj (hQloc ▸ hP1.toIsLoc) hcont h1 hm hTu hch (fun v hv => by
      rw [hQι]
      funext i
      have h0' := congrFun (hP0.η_zero v hv) i
      simp only [dualSolution, dl, hT.η_zero v hv, Pi.zero_apply, TrivSqZeroExt.inr_zero, add_zero]
      show TrivSqZeroExt.inl ((toK 𝔶) (((uS O D.K m).map φ).η v i)) = 0
      rw [h0', Pi.zero_apply, map_zero, TrivSqZeroExt.inl_zero]) hfr
  have hEs : ∀ r ∈ sols O m S, E r = 0 := fun r hr => by
    rw [← hF2 r, (sols_le_ker F).2 (hQdef ▸ hQ) hr, TrivSqZeroExt.snd_zero]
  refine ⟨d, ⟨hdDer, fun r hr => ?_⟩, hmap, Submodule.span _ {w}, Submodule.fg_span_singleton w, fun r => ?_⟩
  · rcases hr with hr | ⟨ℓ, rfl⟩
    · rw [hd, hEs r hr, map_zero, mul_zero]
    · rw [hd, hEloc ℓ, map_zero, mul_zero]
  · exact Submodule.mem_span_singleton.2 ⟨E r, by rw [Algebra.smul_def, hd, mul_comm]⟩

theorem tan_eq_of_tanSol [𝔶.IsPrime] [CA.IsCNL (𝒰 O D.K n ⧸ 𝔶)] {m : ℕ} (φ : 𝒰 O D.K m →ₐ[O] (𝒰 O D.K n ⧸ 𝔶)) [IsLocalHom φ]
    {s s' : Set (𝒰 O D.K m)} {d d' : 𝒰 O D.K m →ₗ[O] Kap 𝔶}
    (hd : d ∈ Tan ((toK 𝔶).comp φ) s) (hd' : d' ∈ Tan ((toK 𝔶).comp φ) s')
    {N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)} (hN : N.FG) (hdN : ∀ r, d r ∈ N) (hdN' : ∀ r, d' r ∈ N)
    (h : (uS O D.K m).map d = (uS O D.K m).map d') : d = d' := by
  classical
  have := local_alg_quot (O := O) (D := D) (n := n) (𝔶 := 𝔶)
  have : AnalyticLocalRing O (𝒰 O D.K n ⧸ 𝔶) := AnalyticLocalRing.of_isCNL
  have inj := IsFractionRing.injective (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)
  obtain ⟨u, hu0, hu⟩ := exists_den hN
  have lift : ∀ e : 𝒰 O D.K m →ₗ[O] Kap 𝔶, (∀ a b, e (a * b) = (toK 𝔶).comp φ a * e b + (toK 𝔶).comp φ b * e a) →
      (∀ r, e r ∈ N) → ∃ E ∈ Tan φ (∅ : Set (𝒰 O D.K m)), ∀ r, algebraMap _ (Kap 𝔶) (E r) = u • e r := by
    intro e he heN
    choose E0 hE0 using fun r => hu _ (heN r)
    let E : 𝒰 O D.K m →ₗ[O] (𝒰 O D.K n ⧸ 𝔶) :=
      { toFun := E0
        map_add' := fun a b => inj (by rw [hE0, map_add, map_add, hE0, hE0, smul_add])
        map_smul' := fun c a => inj (by
          rw [hE0, map_smul, RingHom.id_apply, smul_comm]
          have : algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (c • E0 a) = c • algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (E0 a) := by
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
          rw [this, hE0]) }
    refine ⟨E, ⟨fun a b => inj ?_, fun _ h => h.elim⟩, hE0⟩
    show algebraMap _ (Kap 𝔶) (E0 (a * b)) = algebraMap _ (Kap 𝔶) (φ a * E0 b + φ b * E0 a)
    rw [hE0, he, map_add, map_mul, map_mul, hE0, hE0]
    simp only [AlgHom.comp_apply, toK, IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    ring
  obtain ⟨E, hE, hEd⟩ := lift d hd.1 hdN
  obtain ⟨E', hE', hEd'⟩ := lift d' hd'.1 hdN'
  have d1 : ∀ (t : Set (𝒰 O D.K m)) (e : 𝒰 O D.K m →ₗ[O] Kap 𝔶), e ∈ Tan ((toK 𝔶).comp φ) t → e 1 = 0 := fun t e he => by
    have := SerAux.tan_const he 1; rwa [map_one] at this
  have hX : ∀ a, d (Ser.X O a) = d' (Ser.X O a) := fun a => by
    have e := congrArg (fun P : Sol D.K m (Kap 𝔶) => P.co a) h
    rw [co_map_lin d (map_add d) (d1 s d hd) (map_zero d), co_map_lin d' (map_add d') (d1 s' d' hd') (map_zero d')] at e
    exact add_right_cancel e
  have hEE : E = E' := Ser.tan_ext φ hE hE' fun a => inj (by rw [hEd, hEd', hX])
  ext r
  have e1 := hEd r
  rw [hEE, hEd'] at e1
  have hu' : algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) u ≠ 0 := fun h0 => hu0 (inj (by rw [h0, map_zero]))
  rw [Algebra.smul_def, Algebra.smul_def] at e1
  exact (mul_left_cancel₀ hu' e1).symm
theorem tangentCocycle_spec {m : ℕ} {A R : Type} [CommRing A] [Field R] [Algebra A R] (S : D.K.Lev) {P T : Sol D.K m R}
    (hP : IsTanSol A S P (zeroTan P)) (hT : IsTanSol A S P T) (hP0 : ∀ j, P.t j = 0)
    (hj : ∀ v : WildPrime D.K, IsUnit (TriangularMonoid.of P.t (P.j v))) :
    (∀ g g', solAlg P (g * g') = solAlg P g * solAlg P g') ∧ (∀ g, IsUnit (solAlg P g)) ∧
    (∀ g g', tangentCocycle P T (g * g') = tangentCocycle P T g + solAlg P g * tangentCocycle P T g' * Ring.inverse (solAlg P g)) ∧
    (∀ g ∈ inertiaOff D.K.G S.set, tangentCocycle P T g = 0) ∧
    (∀ (i l : Fin (m + 1)), IsCont A fun g => (tangentCocycle P T g).y i l) ∧ (∀ j, IsCont A fun g => (tangentCocycle P T g).u j) ∧
    ∀ v : WildPrime D.K, ∃ b : MatrixVectorAlgebra m R, ∀ g : Dec v.1, tangentCocycle P T g = solAlg P g * b * Ring.inverse (solAlg P g) - b := by
  classical
  open ArtinAllFieldsProofs.PointsAsAlgebraElements ArtinAllFieldsProofs.TangentSolutionOfCocycle in
  have hPt : P.t = 0 := funext hP0
  have efst : ∀ a b : El m R, (elD a b).map fs = a := fun a b => by
    refine El.ext ?_ ?_
    · ext i l; simp [elD, dl]
    · funext j; simp [elD, dl]
  have esnd : ∀ a b : El m R, (elD a b).map TrivSqZeroExt.snd = b := fun a b => by
    refine El.ext ?_ ?_
    · ext i l; simp [elD, dl]
    · funext j; simp [elD, dl]
  have hTt : (dualSolution P T).t = 0 := funext fun j => by simp [dualSolution, dl, hP0, hT.t]
  have fs0 : (fs : DualNumber R →+* R) ∘ (0 : Fin m → DualNumber R) = 0 := funext fun _ => by simp
  have oneX : (dualSolution P T).x 1 = 1 := hT.one
  have mulX : ∀ g h, (dualSolution P T).x (g * h) = groupLaw₂ 0 ((dualSolution P T).x g) ((dualSolution P T).x h) := fun g h => by
    rw [hT.mul, hTt]
  have hfx : ∀ g, ((dualSolution P T).x g).map fs = P.x g := fun g => efst _ _
  have oneP : P.x 1 = 1 := by rw [← hfx, oneX, El.map_one]
  have mulP : ∀ g h, P.x (g * h) = groupLaw₂ 0 (P.x g) (P.x h) := fun g h => by
    rw [← hfx, mulX, map_groupMul, fs0, hfx, hfx]
  have hmul : ∀ g h, solAlg P (g * h) = solAlg P g * solAlg P h := algOf_mul oneP mulP
  have hu : ∀ g, IsUnit (solAlg P g) := isUnit_algOf oneP mulP
  have hinv : ∀ g, Ring.inverse (solAlg P g) = solAlg P g⁻¹ := inverse_algOf oneP mulP
  have hdu : ∀ g, solAlg (dualSolution P T) g = MatrixVectorAlgebra.du (solAlg P g) (tanAlg P T g) := fun g => by
    rw [MatrixVectorAlgebra.eq_dualElement (solAlg (dualSolution P T) g)]
    congr 1
    show (algOf (dualSolution P T).x g).map (fs : DualNumber R →+* R) = algOf P.x g
    rw [← algOf_map]
    simp only [hfx]
  have hder : ∀ g g', tanAlg P T (g * g') = tanAlg P T g * solAlg P g' + solAlg P g * tanAlg P T g' := fun g g' => by
    have e : solAlg (dualSolution P T) (g * g') = solAlg (dualSolution P T) g * solAlg (dualSolution P T) g' := algOf_mul oneX mulX g g'
    rw [hdu, hdu, hdu, MatrixVectorAlgebra.dualElement_mul] at e
    exact (dualElement_inj e).2
  have cX : IsCont A fun g => solAlg (dualSolution P T) g := by
    refine isCont_algOf (x := (dualSolution P T).x) (fun i l => isCont_inl_add_inr ?_ ?_) fun j => isCont_inl_add_inr (hT.cont (.e j)).1 (hT.cont (.e j)).2
    · exact ((hT.cont (.y i l)).1.add (IsCont.const ((1 : Mat m R) i l))).congr fun g => by simp [ElementCoordinate.val]
    · exact ((hT.cont (.y i l)).2.add (IsCont.const ((1 : Mat m R) i l))).congr fun g => by simp [ElementCoordinate.val]
  have cC : IsCont A fun g => tangentCocycle P T g := by
    have cP : IsCont A (solAlg P) := isCont_algOf
      (fun i l => ((hT.cont (.y i l)).1.add (IsCont.const ((1 : Mat m R) i l))).congr fun g => by simp [ElementCoordinate.val])
      fun j => (hT.cont (.e j)).1
    exact ((cX.map mapSndL).mul (cP.comp continuous_inv)).congr fun g => by
      rw [tangentCocycle, hinv]; rfl
  refine ⟨hmul, hu, fun g g' => ?_, fun g hg => ?_, (isCont_iff_components.1 cC).1, (isCont_iff_components.1 cC).2, fun v => ?_⟩
  · rw [tangentCocycle, tangentCocycle, tangentCocycle, hinv, hinv g, hinv g', hder, mul_inv_rev, hmul]
    have e : solAlg P g' * solAlg P g'⁻¹ = 1 := algOf_mul_inv oneP mulP g'
    calc (tanAlg P T g * solAlg P g' + solAlg P g * tanAlg P T g') * (solAlg P g'⁻¹ * solAlg P g⁻¹)
        = tanAlg P T g * (solAlg P g' * solAlg P g'⁻¹) * solAlg P g⁻¹ +
          solAlg P g * (tanAlg P T g' * solAlg P g'⁻¹) * solAlg P g⁻¹ := by noncomm_ring
      _ = _ := by rw [e, mul_one]
  · have h1 : solAlg (dualSolution P T) g = 1 := algOf_one_of (hT.unr g hg)
    rw [tangentCocycle, (dualElement_inj ((hdu g).symm.trans (h1.trans MatrixVectorAlgebra.dualElement_one_zero.symm))).2, zero_mul]
  · have hjv : IsUnit (TriangularMonoid.of (0 : Fin m → R) (P.j v)) := by rw [← hPt]; exact hj v
    obtain ⟨tj, uJ⟩ := isUnit_of_gt hjv
    let E : MatrixVectorAlgebra m (DualNumber R) := toMatrixAlgebraElement ((dualSolution P T).j v)
    let J' : MatrixVectorAlgebra m R := E.map TrivSqZeroExt.snd
    refine ⟨-(J' * Ring.inverse (toMatrixAlgebraElement (P.j v))), fun g => ?_⟩
    let C : MatrixVectorAlgebra m R := toMatrixAlgebraElement (P.c v g)
    refine cob_of_frame (C := C) (hu _) uJ ?_
    have hfj : ((dualSolution P T).j v).map fs = P.j v := efst _ _
    have : IsLocalHom (fs : DualNumber R →+* R) := ⟨fun x hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hx⟩
    have tjX : ∀ j, IsUnit (tail j ((dualSolution P T).j v).y) := fun j => by
      refine IsUnit.of_map (fs : DualNumber R →+* R) _ ?_
      rw [← tail_map, show ((dualSolution P T).j v).y.map fs = (P.j v).y from congrArg El.y hfj]
      exact tj j
    have eE : MatrixVectorAlgebra.du (toMatrixAlgebraElement (P.j v)) J' = E := by
      conv_rhs => rw [MatrixVectorAlgebra.eq_dualElement E]
      congr 1
      show toMatrixAlgebraElement (P.j v) = (toMatrixAlgebraElement ((dualSolution P T).j v)).map (fs : DualNumber R →+* R)
      rw [← ofEl_map_localHom, hfj]
    have f0 : groupLaw₂ 0 (P.x g) (P.j v) = groupLaw₂ 0 (P.j v) (P.c v g) := by
      have e := congrArg (El.map (fs : DualNumber R →+* R)) (hT.frame v g)
      rw [hTt, map_groupMul, map_groupMul, fs0, hfx, hfj] at e
      rw [e, show ((dualSolution P T).c v g).map fs = P.c v g from efst _ _]
    have tc : ∀ j, IsUnit (tail j (P.c v g).y) := fun j => by
      have e := congrArg (fun z : El m R => tail j z.y) f0
      simp only [groupMul_y_eq_algebraMul, tail_mul] at e
      exact isUnit_of_mul_isUnit_right (x := tail j (P.j v).y) (e ▸ (isUnit_tail oneP mulP j _).mul (tj j))
    have hTc : (dualSolution P T).c v g = (P.c v g).map (il : R →+* DualNumber R) := by
      obtain ⟨cy, ce⟩ := hT.c v g
      refine El.ext ?_ ?_
      · ext i l <;> simp [dualSolution, elD, dl, cy]
      · funext j; ext <;> simp [dualSolution, elD, dl, ce]
    rw [eE, ← hdu, dualElement_zero_eq_map]
    have tcX : ∀ j, IsUnit (tail j (C.map (il : R →+* DualNumber R)).y) := fun j => by
      show IsUnit (tail j ((P.c v g).y.map (il : R →+* DualNumber R)))
      rw [tail_map]; exact (tc j).map _
    refine eq_of_toEl_eq_of_isUnit_tail (fun j => ?_) ?_
    · rw [MatrixVectorAlgebra.mul_y, tail_mul]
      exact (tjX j).mul (tcX j)
    · rw [toEl_mul_eq_gmul, toEl_mul_eq_gmul, toEl_ofEl_of_isUnit_tail tjX, toEl_map_comm, toEl_ofEl_of_isUnit_tail tc, ← hTc]
      show groupLaw₂ 0 (toEl (algOf (dualSolution P T).x g)) _ = _
      rw [toElement_algebraOf oneX mulX]
      have e := hT.frame v g
      rwa [hTt] at e

theorem tangentSolution_of_cocycle {m : ℕ} {A R : Type} [CommRing A] [Field R] [Algebra A R] (S : D.K.Lev) {P : Sol D.K m R}
    (hP : IsTanSol A S P (zeroTan P)) (hP0 : ∀ j, P.t j = 0)
    (hPη : ∀ v : TamePrime D.K, v.1 ∉ S.primes → P.η v = 0)
    (hτ : ∀ v : TamePrime D.K, v.1 ∈ S.primes → tau v.1 * frob v.1 = frob v.1 * tau v.1)
    (hsep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → Pairwise fun i l => (P.x (frob v.1)).y i i ≠ (P.x (frob v.1)).y l l)
    (c : D.K.G → MatrixVectorAlgebra m R)
    (hc : ∀ g g', c (g * g') = c g + solAlg P g * c g' * Ring.inverse (solAlg P g))
    (hunr : ∀ g ∈ inertiaOff D.K.G S.set, c g = 0)
    (hcont : (∀ (i l : Fin (m + 1)), IsCont A fun g => (c g).y i l) ∧ ∀ j, IsCont A fun g => (c g).u j)
    (hb : ∀ v : WildPrime D.K, ∃ b : MatrixVectorAlgebra m R, ∀ g : Dec v.1, c g = solAlg P g * b * Ring.inverse (solAlg P g) - b) :
    ∃ T : Sol D.K m R, IsTanSol A S P T ∧ tangentCocycle P T = c ∧
      ∀ N : Submodule A R, N.FG → Bdd N P → (∀ g i l, (c g).y i l ∈ N) → (∀ g j, (c g).u j ∈ N) →
        ∃ N' : Submodule A R, N'.FG ∧ Bdd N' T := by
  classical
  open ArtinAllFieldsProofs.PointsAsAlgebraElements ArtinAllFieldsProofs.TangentSolutionOfCocycle in
  have hPt : P.t = 0 := funext hP0
  have efst : ∀ a b : El m R, (elD a b).map fs = a := fun a b => by
    refine El.ext ?_ ?_
    · ext i l; simp [elD, dl]
    · funext j; simp [elD, dl]
  have hzt : (dualSolution P (zeroTan P)).t = 0 := funext fun j => by simp [dualSolution, dl, zeroTan, hP0]
  have fs0 : (fs : DualNumber R →+* R) ∘ (0 : Fin m → DualNumber R) = 0 := funext fun _ => by simp
  have oneP : P.x 1 = 1 := by
    have e := congrArg (El.map (fs : DualNumber R →+* R)) hP.one
    simp only [dualSolution] at e
    rwa [efst, El.map_one] at e
  have mulP : ∀ g h, P.x (g * h) = groupLaw₂ 0 (P.x g) (P.x h) := fun g h => by
    have e := congrArg (El.map (fs : DualNumber R →+* R)) (hP.mul g h)
    rw [hzt, map_groupMul, fs0] at e
    simp only [dualSolution] at e
    rwa [efst, efst, efst] at e
  have unrP : ∀ g ∈ inertiaOff D.K.G S.set, P.x g = 1 := fun g hg => by
    have e := congrArg (El.map (fs : DualNumber R →+* R)) (hP.unr g hg)
    simp only [dualSolution] at e
    rwa [efst, El.map_one] at e
  have chartP : ∀ v : TamePrime D.K, (P.x (tau v.1)).y = 1 + orderPolyShift 0 (P.η v) (P.x (frob v.1)).y := fun v => by
    have e := congrArg (fun M : Mat m (DualNumber R) => M.map fs) (hP.chart v)
    rw [hzt, Matrix.map_add fs (map_add fs), map_orderPolyShift, fs0, Matrix.map_one fs (map_zero fs) (map_one fs)] at e
    have e1 : ∀ g, ((dualSolution P (zeroTan P)).x g).y.map fs = (P.x g).y := fun g =>
      congrArg El.y (efst (P.x g) ((zeroTan P).x g))
    have e2 : fs ∘ (dualSolution P (zeroTan P)).η v = P.η v := funext fun i => by simp [dualSolution, dl]
    rwa [e1, e1, e2] at e
  have frameP : ∀ (v : WildPrime D.K) (g : Dec v.1), groupLaw₂ 0 (P.x g) (P.j v) = groupLaw₂ 0 (P.j v) (P.c v g) := fun v g => by
    have e := congrArg (El.map (fs : DualNumber R →+* R)) (hP.frame v g)
    rw [hzt, map_groupMul, map_groupMul, fs0] at e
    simp only [dualSolution] at e
    rwa [efst, efst, efst] at e
  have hone : solAlg P 1 = 1 := algOf_one_of oneP
  have hmul : ∀ g h, solAlg P (g * h) = solAlg P g * solAlg P h := algOf_mul oneP mulP
  have hto : ∀ g, toEl (solAlg P g) = P.x g := toElement_algebraOf oneP mulP
  let Z : D.K.G → MatrixVectorAlgebra m (DualNumber R) := ArtinAllFieldsProofs.TangentSolutionOfCocycle.lift (solAlg P) c
  have hZ1 : ∀ g, (toEl (Z g)).map fs = P.x g := fun g => by rw [← toEl_map_comm, lift_fst, hto]
  have hZy : ∀ g i, ((Z g).y i i).fst = (P.x g).y i i := fun g i => by simp [Z, ArtinAllFieldsProofs.TangentSolutionOfCocycle.lift, solAlg]
  choose b hb using hb
  have hη : ∀ v : TamePrime D.K, ∃ η' : Fin (m + 1) → R, (v.1 ∉ S.primes → η' = 0) ∧
      (Z (tau v.1)).y = 1 + orderPolyShift 0 (fun i => dl (P.η v i) (η' i)) (Z (frob v.1)).y := fun v => by
    by_cases hv : v.1 ∈ S.primes
    · have sep : ∀ i l, i ≠ l → IsUnit ((Z (frob v.1)).y i i - (Z (frob v.1)).y l l) := fun i l h =>
        TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
          rw [TrivSqZeroExt.fst_sub, hZy, hZy, isUnit_iff_ne_zero, sub_ne_zero]
          exact hsep v hv h)
      have comm : Z (frob v.1) * Z (tau v.1) = Z (tau v.1) * Z (frob v.1) := by
        rw [← lift_mul hone hmul hc, ← lift_mul hone hmul hc, hτ v hv]
      obtain ⟨η, e⟩ := chart_exists sep (congrArg MatrixVectorAlgebra.y comm)
      have e' := congrArg (fun M : Mat m (DualNumber R) => M.map fs) e
      rw [Matrix.map_add fs (map_add fs), map_orderPolyShift, fs0, Matrix.map_one fs (map_zero fs) (map_one fs)] at e'
      have hy : ∀ g, (Z g).y.map fs = (P.x g).y := fun g => by rw [← hZ1]; rfl
      rw [hy, hy, chartP v] at e'
      have e2 : P.η v = fs ∘ η := chart_inj
        (fun i l h => isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hsep v hv h))) (add_left_cancel e')
      refine ⟨fun i => (η i).snd, fun h => absurd hv h, ?_⟩
      convert e using 4 with i
      rw [e2]
      exact TrivSqZeroExt.inl_fst_add_inr_snd_eq (η i)
    · refine ⟨0, fun _ => rfl, ?_⟩
      have hi : tau v.1 ∈ inertiaOff D.K.G S.set := ⟨v.1.place, mt S.mem_primes.2 hv, (isTau_tau v.2).1.1.1⟩
      have h1 : Z (tau v.1) = 1 := by
        show MatrixVectorAlgebra.du (solAlg P (tau v.1)) (c (tau v.1) * solAlg P (tau v.1)) = 1
        rw [hunr _ hi, show solAlg P (tau v.1) = 1 from algOf_one_of (unrP _ hi), zero_mul, MatrixVectorAlgebra.dualElement_one_zero]
      rw [h1, hPη v hv]
      simp [dl, orderPolyShift]
  choose ηd hη0 hηc using hη
  let jE : ∀ v : WildPrime D.K, El m (DualNumber R) := fun v =>
    groupLaw₂ 0 (toEl (MatrixVectorAlgebra.du 1 (-b v))) ((P.j v).map (il : R →+* DualNumber R))
  have hj1 : ∀ v, (jE v).map fs = P.j v := fun v => by
    have hc1 : ((P.j v).map (il : R →+* DualNumber R)).map fs = P.j v := by ext <;> simp
    show (groupLaw₂ 0 _ _).map fs = _
    rw [map_groupMul, fs0, ← toEl_map_comm, dualElement_map_fst, toEl_one_eq_one, one_groupMul, hc1]
  let T : Sol D.K m R :=
    { w := 0
      δ := fun _ _ _ => 0
      t := 0
      c := fun _ _ => ⟨0, 0⟩
      x := fun g => (toEl (Z g)).map TrivSqZeroExt.snd
      η := ηd
      j := fun v => (jE v).map TrivSqZeroExt.snd }
  have hTt : (dualSolution P T).t = 0 := funext fun j => by simp [dualSolution, dl, T, hP0]
  have helD : ∀ (e : El m (DualNumber R)) (a : El m R), e.map fs = a → elD a (e.map TrivSqZeroExt.snd) = e := by
    rintro e a rfl
    refine El.ext ?_ ?_
    · ext i l <;> simp [elD, dl]
    · funext j; ext <;> simp [elD, dl]
  have hTx : ∀ g, (dualSolution P T).x g = toEl (Z g) := fun g => helD _ _ (hZ1 g)
  have hTj : ∀ v, (dualSolution P T).j v = jE v := fun v => helD _ _ (hj1 v)
  have hTc : ∀ (v : WildPrime D.K) (g : Dec v.1), (dualSolution P T).c v g = (P.c v g).map (il : R →+* DualNumber R) := fun v g => by
    refine El.ext ?_ ?_
    · ext i l <;> simp [dualSolution, elD, dl, T]
    · funext j; ext <;> simp [dualSolution, elD, dl, T]
  have cy : ∀ i l, IsCont A fun g => (P.x g).y i l := fun i l =>
    ((hP.cont (.y i l)).1.add (IsCont.const ((1 : Mat m R) i l))).congr fun g => by simp [ElementCoordinate.val]
  have ca : IsCont A (solAlg P) := isCont_algOf cy fun j => (hP.cont (.e j)).1
  obtain ⟨zy, ze⟩ := isCont_snd_lift ca (isCont_iff_components.2 hcont)
  have cT : ∀ a : ElementCoordinate m, IsCont A fun g : D.K.G => ElementCoordinate.val (T.x g) a := by
    rintro (⟨i, l⟩ | ⟨j⟩)
    · exact ((zy i l).sub (IsCont.const ((1 : Mat m R) i l))).congr fun g => rfl
    · exact ze j
  have isT : IsTanSol A S P T :=
    { w := rfl
      δ := fun _ _ _ => rfl
      t := fun _ => rfl
      c := fun _ _ => ⟨rfl, rfl⟩
      one := by rw [hTx]; exact toEl_lift_one_eq_one hone hmul hc
      mul := fun g h => by rw [hTt, hTx, hTx, hTx]; exact toEl_lift_mul_eq_gmul hone hmul hc g h
      cont := fun a => ⟨(hP.cont a).1, cT a⟩
      unr := fun g hg => by
        rw [hTx]
        show toEl (MatrixVectorAlgebra.du (solAlg P g) (c g * solAlg P g)) = 1
        rw [hunr g hg, show solAlg P g = 1 from algOf_one_of (unrP g hg), zero_mul, MatrixVectorAlgebra.dualElement_one_zero, toEl_one_eq_one]
      chart := fun v => by rw [hTt, hTx, hTx]; exact hηc v
      η_zero := hη0
      frame := fun v g => by
        rw [hTt, hTx, hTj, hTc]
        show groupLaw₂ 0 _ (groupLaw₂ 0 _ _) = groupLaw₂ 0 (groupLaw₂ 0 _ _) _
        rw [← groupMul_assoc, ← toEl_mul_eq_gmul, lift_frame hone hmul hc (hb v g), toEl_mul_eq_gmul, groupMul_assoc, groupMul_assoc]
        congr 1
        have e := congrArg (El.map (il : R →+* DualNumber R)) (frameP v g)
        rw [map_groupMul, map_groupMul, show (il : R →+* DualNumber R) ∘ (0 : Fin m → R) = 0 from funext fun _ => by simp] at e
        rw [dualElement_zero_eq_map, toEl_map_comm, hto]
        exact e }
  refine ⟨T, isT, funext fun g => ?_, ?_⟩
  · have e1 : solAlg (dualSolution P T) g = Z g := by
      show algOf (dualSolution P T).x g = Z g
      rw [show (dualSolution P T).x = fun g => toEl (Z g) from funext hTx]
      exact algOf_lift hone hmul hc g
    show tanAlg P T g * _ = _
    rw [tanAlg, e1]
    show (MatrixVectorAlgebra.du (solAlg P g) (c g * solAlg P g)).map TrivSqZeroExt.snd * _ = _
    rw [MatrixVectorAlgebra.du_map_snd, mul_assoc, Ring.mul_inverse_cancel _ (show IsUnit (solAlg P g) from isUnit_algOf oneP mulP g), mul_one]
  · intro N _ _ _ _
    choose Nx hNfg hPow_mulVec_mem_graded_sub hNc using cT
    have : Finite (WildPrime D.K) :=
      .of_injective (fun v => (⟨v.1, Wild.mem v.2 S⟩ : S.primes)) fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have : Finite {v : TamePrime D.K // v.1 ∈ S.primes} :=
      .of_injective (fun v => (⟨v.1.1, v.2⟩ : S.primes)) fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    let s : Set R := {-1} ∪ Set.range (fun q : {v : TamePrime D.K // v.1 ∈ S.primes} × Fin (m + 1) => ηd q.1.1 q.2) ∪
      Set.range fun q : WildPrime D.K × ElementCoordinate m => ElementCoordinate.val (T.j q.1) q.2
    refine ⟨(⨆ a, Nx a) ⊔ Submodule.span A s, (Submodule.fg_iSup _ hNfg).sup (Submodule.fg_span ?_), ?_⟩
    · exact ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
    have hs : ∀ {x}, x ∈ s → x ∈ (⨆ a, Nx a) ⊔ Submodule.span A s := fun hx =>
      Submodule.mem_sup_right (Submodule.subset_span hx)
    have hneg : (-1 : R) ∈ (⨆ a, Nx a) ⊔ Submodule.span A s := hs (.inl (.inl rfl))
    rintro (((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
    · exact Submodule.zero_mem _
    · show (0 : R) - 1 ∈ _
      rwa [zero_sub]
    · exact Submodule.zero_mem _
    · rcases a with ⟨i, l⟩ | ⟨j⟩
      · show ((0 : Mat m R) - 1) i l ∈ _
        rw [zero_sub, Matrix.neg_apply, Matrix.one_apply]
        split_ifs
        · exact hneg
        · rw [neg_zero]; exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
    · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem a (hPow_mulVec_mem_graded_sub a g))
    · show ηd v i ∈ _
      by_cases hv : v.1 ∈ S.primes
      · exact hs (.inl (.inr ⟨(⟨v, hv⟩, i), rfl⟩))
      · rw [hη0 v hv]; exact Submodule.zero_mem _
    · exact hs (.inr ⟨(v, a), rfl⟩)

theorem IsTanSol.withFrames {m : ℕ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {S : D.K.Lev} {P T : Sol D.K m R}
    (hT : IsTanSol A S P T) (jd : WildPrime D.K → El m R)
    (hfr : ∀ (v : WildPrime D.K) (g : Dec v.1), groupLaw₂ (dualSolution P { T with j := jd }).t ((dualSolution P { T with j := jd }).x g)
      ((dualSolution P { T with j := jd }).j v) = groupLaw₂ (dualSolution P { T with j := jd }).t ((dualSolution P { T with j := jd }).j v)
      ((dualSolution P { T with j := jd }).c v g)) :
    IsTanSol A S P { T with j := jd } :=
  ⟨hT.w, hT.δ, hT.t, hT.c, hT.one, hT.mul, hT.cont, hT.unr, hT.chart, hT.η_zero, hfr⟩

end ArtinAllFieldsProofs.TwoBlockLinking
