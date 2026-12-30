import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageTensorLemmas
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.WittCoefficients
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.PatchingPoints
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram mono)
open ArtinAllFields.Pat (StageIndex₂ Qt StageRing)
open ArtinAllFields.Cx (part IsClassFn)
open MonoidAlgebra (single mapRingHom)
variable {p N n k c₀ : ℕ} (j : ℕ) [NeZero j] [NeZero N] [Fact p.Prime] [Stable p] {E : ImagQuad p} {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev}
  {W P C B α D Q E₀ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [Field P] [CharP P p] [PerfectRing P p] [Algebra (ZMod p) P] [Algebra ℤ_[p] P] [Preorder C]
  [CommGroup D] [Finite D] [CommGroup Q] [Finite Q] (κ : ArtinAllFields.Pat.KroneckerClassFamily E W) {T : Tori le S N n} {U : Levels C T.g} {g : MulAut Q} {U' : Levels C g}

omit [Stable p] [NeZero N] [Finite Q] in
theorem exists_points_projection {b : T.𝒬 →* Q} (su : Function.Surjective b) (hg : ∀ x, b (T.g x) = g (b x)) (hU : ∀ c, U'.U c = (U.U c).map b) (k c) :
    ∃ pr : Pts p U k c → Pts p U' k c, (∀ (y : Pts p U k c) (x : T.𝒬), y.1 = x → (pr y).1 = b x) ∧ (b.ker ≤ U.U c → Function.Bijective pr) := by
  let f := QuotientGroup.map (U.U c) (U'.U c) b (Subgroup.map_le_iff_le_comap.1 (hU c).ge)
  have act (i y) : U'.act c i (f y) = f (U.act c i y) := by
    obtain ⟨y⟩ := y
    refine congrArg QuotientGroup.mk (?_ : (g ^ i) (b y) = b ((T.g ^ i) y))
    induction i with
    | zero => rfl
    | succ i e => simp only [pow_succ', MulAut.mul_apply, e, hg]
  refine ⟨fun y => ⟨f y, (act _ _).trans (congrArg f y.2)⟩, fun _ _ => congrArg f, fun le => ?_⟩
  have inj : Function.Injective f := (injective_iff_map_eq_one f).2 <| QuotientGroup.mk_surjective.forall.2 fun x e =>
    (QuotientGroup.eq_one_iff x).2 ((Subgroup.comap_map_eq_self le).le ((hU c).le ((QuotientGroup.eq_one_iff _).1 e)))
  refine ⟨fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)), ?_⟩
  rintro ⟨⟨y⟩, m⟩
  obtain ⟨y, rfl⟩ := su y
  exact ⟨⟨y, inj ((act _ _).symm.trans m)⟩, rfl⟩

theorem StageTensor.integral_comap {A A' J K : Type} [CommRing A] [CommRing A'] [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A'] [SmallCategory J] [SmallCategory K]
    [CommGroup B] {β : B →* A} (β' : B →* A') (X : Pat.Obj p β K) (Y : LinearComplexDiagram A' K) (v : J ⥤ K) (r : ∀ c, Y.obj c →+ X.obj c)
    (h : Pat.Integral X.lift (Y.cx (p ^ j) β') (X.cx p β) (fun c => r c.1) fun _ x => x) :
    Pat.Integral (X.lift.comap (Pat.ix B v)) ((Y.comap v).cx (p ^ j) β') ((X.comap v).cx p β) (fun c => r (v.obj c.1)) fun _ x => x := by
  have := Pat.ChainLaws.pull h (X.lift.sph_comap (Pat.ix B v))
  exact this

variable (h : IsNeat T U) {V : LatMap p B T.g n} {V' : LatMap p B g n} (l : k ≤ n) {a : StageIndex₂} {ι : ∀ k, E₀ → (L k).StageField a.2}
  {τ : ∀ k, Torus ((L k).StageField a.2) N →* D × Q} {la : ∀ k, ArtinAllFields.Pat.StageIdeles (L k) a → α → P × D}
  (G : Stage n (fun k => (L k).side a.2) (fun k => (S.above (le k)).st a.2) ι g c₀ τ la)

set_option maxHeartbeats 1000000 in
open scoped Classical in
theorem stageModel {b : T.𝒬 →* Q} (su : Function.Surjective b) (hg : ∀ x, b (T.g x) = g (b x)) (hU : ∀ c, U'.U c = (U.U c).map b)
    (hV : ∀ t, V'.ν t = b (V.ν t)) {lev : C → ℕ} (hlev : ∀ c, lev c ≤ a.1 → b.ker ≤ U.U c) (big : j ≤ a.1 + 1)
    (ag : ArtinAllFields.Pat.Agree N (ArtinAllFields.Pat.supp (.univ : Set ((S.above (le k)).Fam N)) a.2) .univ) (w : W →+* TruncatedWittQuotient p j P)
    (ψ : Qt ((S.above (le k)).Tor N) a.1 →* D × Q) (hτ : ∀ t, τ k t = ψ (toT _ N a t)) (hψ : ∀ t : (S.above (le k)).Tor N, (ψ t).2 = b (T.q k t))
    (ε : Qt ((S.above (le k)).Tor N) a.1 →* TruncatedWittQuotient p j P)
    (hε : ∀ t, w (algebraMap ℤ_[p] W (((L k).side a.2).wt (R := ℤ_[p]) ((S.above (le k)).st a.2) 1 t)) = ε (toT _ N a t))
    {χ : (S.above (le k)).Tor N → MonoidAlgebra (TruncatedWittQuotient p j P) D} (hχ : ∀ t, χ t = single (ψ t).1 (ε t))
    {lw : α → D → ArtinAllFields.Pat.StageIdeles (L k) a → W} (clw : ∀ x d, IsClassFn ((S.above (le k)).st a.2) (lw x d))
    (hla : ∀ x d z, TruncatedWittQuotient.red p j P (w (lw x d z)) = if (la k z x).2 = d then (la k z x).1 else 0)
    {c : ArtinAllFields.Cx.Ker N N ((L k).StageField a.2) P} (hc : ∀ s U, c s U = TruncatedWittQuotient.red p j P (w (Zeta.kernel (κ (L k) a.2) N N s U))) (sm cl)
    (Z : letI := G.act; SphericalZetaLift (G.galLev k l) c) :
    Nonempty (StageModel j κ (h.grid V l) (Pat.LayerCategory.lat C B p k) (lev ·.1) a (fun x d z => algebraMap W _ (lw x d z)) (single · 1)
      (mapRingHom D (TruncatedWittQuotient.red p j P)) (TruncatedWittQuotient.monos p j P D) (fun x => single 1 (w x)) χ (G.toLayer l U' V' sm cl Z)) := by
  obtain rfl := funext hχ
  obtain rfl := funext₂ hc
  have := Fintype.ofFinite D
  choose pr val bij using exists_points_projection su hg hU k
  have hq (c) : ∃ q : Qt ((S.above (le k)).Tor N) a.1 →* Pts p U' k c, ∀ t, (q t).1 = (ψ t).2 :=
    ⟨((QuotientGroup.mk' _).comp ((MonoidHom.snd _ _).comp ψ)).codRestrict _ <| QuotientGroup.mk_surjective.forall.2 fun t => by
      have := (pr c ((h.grid V l).q (c, .star _) t)).2
      rwa [val c _ (T.q k t) rfl, ← hψ] at this, fun _ => rfl⟩
  choose q hq using hq
  have prq (c t x) : pr c.1 ((h.grid V l).q c t * x) = q c.1 t * pr c.1 x := Subtype.ext <| by
    obtain ⟨⟨x⟩, m⟩ := x
    rw [val _ _ (T.q k t * x) rfl, Subgroup.coe_mul, val _ _ x rfl, hq, hψ, map_mul]; rfl
  have ch := ArtinAllFields.Pat.isChar (W := W) (.id ((S.above (le k)).Tor N)) a
  let rep (P : Type) [CommRing P] (c) := SmithTheory.permRep (G.θ l U' c) ((MonoidAlgebra.of P D).toHomUnits.comp ((MonoidHom.fst _ _).comp (τ k)))
  have hrep (P : Type) [CommRing P] (c t f x) : rep P c t f x = single (ψ (toT _ N a t)).1 1 * f (q c (toT _ N a t) * x) := by
    rw [← hτ, show q c (toT _ N a t) = G.toPts l U' c t from Subtype.ext (by rw [hq, ← hτ]; rfl), ← inv_inv (G.toPts l U' c t)]; rfl
  have near {P' : Type} [CommRing P'] (π : TruncatedWittQuotient p j P →+* P') : ∃ s : Near (h.grid V l) (fun c => pr c.1) (ArtinAllFields.Pat.stY W (.id ((S.above (le k)).Tor N)) .univ a)
      ((G.chains l U' V' (MonoidAlgebra.of P' D).toHomUnits .univ).comap (Pat.LayerCategory.lat C B p k)), ∀ c,
      StageTensor.Acts (q c.1) (fun x => single 1 (π (w x))) (fun t => single (ψ t).1 (π (ε t))) (s.ρ c) ∧ (∀ t v, rep P' c.1 (part ((S.above (le k)).st a.2) ∘ t)
        (s.ρ c (((L k).side a.2).wt ((S.above (le k)).st a.2) (ArtinAllFields.Pat.chr W (.id ((S.above (le k)).Tor N)) a) t) v) = v) ∧
      ∃ β : _ →+ _, (∀ n y, s.b c n y = β (IsDifferentialGraded.val _ n y)) ∧ ∀ r, ∀ f ∈ ((L k).side a.2).ps _ ((S.above (le k)).st a.2) (ArtinAllFields.Pat.chr W (.id ((S.above (le k)).Tor N)) a), ∀ v,
        β (Sys.of _ r f) v = Sys.of _ r (fun x => s.ρ c (f x) v) ∧ (fun x => s.ρ c (f x) v) ∈ (GammaSpaceModel.stageSys G l U' V' P' (c.1, .star _)).sub r := by
    have z : (p : MonoidAlgebra P' D) ^ j = 0 := by
      simpa only [map_zero, Nat.cast_pow, map_pow, map_natCast] using
        congrArg (((algebraMap P' (MonoidAlgebra P' D)).comp π).comp (algebraMap (ZMod (p ^ j)) _)) (ZMod.natCast_self (p ^ j))
    have ac (c) : ∃ ρ, StageTensor.Acts (q c) (fun x => single 1 (π (w x))) (fun t => single (ψ t).1 (π (ε t))) ρ :=
      StageTensor.exists_acts (q c) ((algebraMap P' (MonoidAlgebra P' D)).comp (π.comp w))
        ⟨⟨fun t => single (ψ t).1 (π (ε t)), by simp only [map_one]; rfl⟩, fun _ _ => by simp⟩ (pow_eq_zero_of_le big z)
    choose ρ ac using ac
    have e (c t v) : rep P' c (part ((S.above (le k)).st a.2) ∘ t)
        (ρ c (((L k).side a.2).wt ((S.above (le k)).st a.2) (ArtinAllFields.Pat.chr W (.id ((S.above (le k)).Tor N)) a) t) v) = v := funext fun x => by
      rw [hrep, StageTensor.wt_chr, (ρ c).map_mul, Module.End.mul_apply, (ac c).const, Pi.smul_apply, (ac c).of, hε]
      simp [← mul_assoc, ← π.map_mul, ← ε.map_mul, -map_mul, ← MonoidAlgebra.one_def]
    choose β hβ is using fun c => exists_ind ch ag (e c)
    refine ⟨⟨fun c => ρ c.1, _, fun c => is c.1, fun {c c'} u => ⟨fun x => Pts.proj u.1.le (((V'.lower l).perm U' _ (.inl u.2)).symm x), ?_⟩⟩,
      fun c => ⟨ac c.1, e c.1, β c.1, fun _ _ => rfl, fun r f m v => ⟨hβ _ r f m v, StageTensor.tensor_mem_induced_coefficients (e c.1) m v⟩⟩⟩
    have sy (x) : ((V'.lower l).perm U' c'.1 (.inl u.2)).symm x = (V'.lower l).pts U' _ u.2 * x := by
      rw [Equiv.symm_apply_eq, LatMap.perm_apply]; simp
    refine ⟨?_, fun n y v => ?_⟩
    · rintro ⟨⟨x⟩, m⟩
      refine Subtype.ext ((val _ _ (V.ν _ * x) rfl).trans ?_)
      rw [Pts.coe_proj, sy, Subgroup.coe_mul, val _ _ x rfl, map_mul, ← hV]; rfl
    change LinearMap.toAddMonoidHom _ (β c.1 (IsDifferentialGraded.val _ n y) v) = β c'.1 (IsDifferentialGraded.val _ n y) _
    generalize IsDifferentialGraded.val _ n y = y
    induction y using Sys.Ch.ind with
    | add _ _ i i' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← i, ← i']; exact AddMonoidHom.map_add ..
    | of r f m =>
      let _ := G.act
      rw [hβ _ r f m, hβ _ r f m]
      refine (((G.galLev k l).isMap_sys ((G.vals l U' V' (MonoidAlgebra.of P' D).toHomUnits).mem ((Pat.LayerCategory.lat C B p k).map u)) (.inr rfl)).map_of
        (StageTensor.tensor_mem_induced_coefficients (e c.1) m v)).trans (congrArg₂ (Sys.of _) (List.map_id'' (fun x => show ArtinAllFields.Cx.vertexEmbeddingMap (ArtinAllFields.Cx.gal _ (1 : Cyc p k)) x = x by simp) r) (funext fun x => ?_))
      refine .trans ?_ ((ac c.1).map (.id _) (ac c'.1) (fun x => Pts.proj u.1.le (((V'.lower l).perm U' _ (.inl u.2)).symm x)) (fun t x => ?_) (f x) v)
      swap
      · rw [sy, sy, mul_left_comm, map_mul]
        exact congrArg (· * _) (Subtype.ext (by rw [Pts.coe_proj, hq, hq]; rfl))
      · change galFn (1 : Cyc p k) _ _ _ = _
        simp [galFn]; rfl
  obtain ⟨⟨up, hu⟩, dn, hd⟩ := near (.id _), near (TruncatedWittQuotient.red p j P)
  choose au _ βu vu hu using hu
  choose ad ed βd vd hd using hd
  have ad' (c : C × _) : StageTensor.Acts (q c.1) (mapRingHom D (TruncatedWittQuotient.red p j P) ∘ fun x => single 1 (w x)) (mapRingHom D (TruncatedWittQuotient.red p j P) ∘ fun t => single (ψ t).1 (ε t))
      (dn.ρ c) := by simpa [Function.comp_def] using ad c
  have red (c r f) : mapRingHom D (TruncatedWittQuotient.red p j P) ∘ up.ρ c r f = dn.ρ c r (mapRingHom D (TruncatedWittQuotient.red p j P) ∘ f) := (au c).map _ (ad' c) id (fun _ _ => rfl) r f
  have ex (c) : ∃ r : (GammaSpaceModel.stageSys G l U' V' (TruncatedWittQuotient p j P) (c, .star _)).Ch →ₛₗ[mapRingHom D (TruncatedWittQuotient.red p j P)] (GammaSpaceModel.stageSys G l U' V' P (c, .star _)).Ch,
      ∀ s, ∀ f ∈ (GammaSpaceModel.stageSys G l U' V' (TruncatedWittQuotient p j P) (c, .star _)).sub s, r (Sys.of _ s f) = Sys.of _ s fun x => mapRingHom D (TruncatedWittQuotient.red p j P) ∘ f x :=
    ⟨_, fun _ _ => (StageTensor.isChange _ _ _ (StageTensor.vals (mapRingHom D (TruncatedWittQuotient.red p j P))) (rep _ c) (rep _ c) fun t v => funext fun x => by simp [StageTensor.vals, hrep]).of⟩
  choose r hr using ex
  have rb (c n y v) : r c.1 (up.b c n y v) = dn.b c n y (mapRingHom D (TruncatedWittQuotient.red p j P) ∘ v) := by
    rw [vu, vd]
    generalize IsDifferentialGraded.val _ n y = y
    induction y using Sys.Ch.ind with
    | add _ _ i i' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← i, ← i']; exact (r c.1).map_add _ _
    | of s f m => rw [(hu c s f m _).1, (hd c s f m _).1]; exact (hr _ _ _ (hu c s f m _).2).trans (congrArg _ (funext fun _ => red c _ _))
  have th : IsThick p j (mapRingHom D (TruncatedWittQuotient.red p j P)) (TruncatedWittQuotient.monos p j P D) (mono D P) := by apply TruncatedWittQuotient.isThick_monos
  refine ⟨⟨_, _, fun c o => bij c.1 (hlev _ o), _, up, dn, ⟨fun c => (au c).const, fun c t f x => prq c t x ▸ (au c).of t f _⟩,
    ⟨fun c => (ad' c).const, fun c t f x => prq c t x ▸ (ad' c).of t f _⟩, fun c => r c.1, rb, fun x c n y f => ?_, ?_⟩⟩
  · have nil : IsNilpotent (p : MonoidAlgebra P D) := by rw [← map_natCast (algebraMap P _), CharP.cast_eq_zero, map_zero]; exact .zero
    let w' := (algebraMap P (MonoidAlgebra P D)).comp ((TruncatedWittQuotient.red p j P).comp w)
    rw [finsum_eq_sum_of_fintype]
    refine (StageTensor.zeta_sum ch.lev nil (InducedChains.isKernel_map nil (Zeta.isKernel (κ (L k) a.2) N N) w') (fun d => StageTensor.classFn (clw x d) w') (single · 1)
      (fun z => by simp [w', hla, apply_ite (single _)]) _).trans (Finset.sum_congr rfl fun d _ => congrArg _ ?_)
    refine (congrArg _ (LinearMap.congr_fun (vd c n y) f)).trans (.trans ?_ (LinearMap.congr_fun (vd c n _) f).symm)
    exact ind_zeta ch ag (ed c) (fun s f m v => (hd c s f m v).1) nil (κ (L k) a.2) (algebraMap W _) w' (ad c).const (StageTensor.classFn (clw x d) _)
      (StageTensor.classFn (clw x d) w') (fun _ => (ad c).const _) n y f
  · have ker (c) := StageTensor.ker th (up.is c) (dn.is c) (red c) (r c.1) (rb c)
    have flat (c) := letI := G.act; StageTensor.flat th ((G.isProj l U' V' sm (MonoidAlgebra.of (TruncatedWittQuotient p j P) D).toHomUnits).sys c _ (.inr rfl))
    have int := GammaSpaceModel.integral_stage (j := j) G l U' V' (G.isProj l U' V' sm _) (fun c => (r c.1).toAddMonoidHom) (fun c => hr c.1) (fun c => ker (c.1, .star _)) flat
    have := StageTensor.integral_comap j (TruncatedWittQuotient.monos p j P D) (G.toLayer l U' V' sm cl Z).X (G.chains l U' V' (MonoidAlgebra.of (TruncatedWittQuotient p j P) D).toHomUnits .univ)
      (Pat.LayerCategory.lat C B p k) (fun c => (r c.1).toAddMonoidHom) int
    exact this

end ArtinAllFields.SphereSpectrum.Lim
