import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CurveOperators
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CompressionGluing
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.JetRatios
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.MiddleDivisor
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormsOfDoubles
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}

section
open MonoidAlgebra
variable {R R' U Q : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing Q] {M M' : Type*} [Monoid M] [Monoid M'] {y : U →+* Q} {𝔮 : Ideal U} {v' : M' → Q} {v : M → Q}
  (P : Partners y 𝔮 v' v) {x : R →+* Q} {x' : R' →+* Q} {F : R'[M']} {g : R[M]} {c : Q}
theorem Partners.eq_smul (h : (mapRingHom M' x' F, c • mapRingHom M x g) ∈ P.H) : lin x' v' F = c * lin x v g := by simpa [lin_map] using P.eq _ h
theorem Partners.enclose (h : (mapRingHom M' x' F, c • mapRingHom M x g) ∈ P.H) (G) : ∃ E, (mapRingHom M' x' (F * G * F), mapRingHom M x g * E * mapRingHom M x g) ∈ P.H :=
  have ⟨E, m⟩ := P.left (mapRingHom M' x' G); ⟨c • c • E, by simpa using mul_mem (mul_mem h m) h⟩
theorem unit_aux (q : 𝔮.IsPrime) (s : U →+* Q) (le : RingHom.ker s ≤ 𝔮) {u u' t t' c : U} {a a'} (e : a' = s c * a) (h' : s u' * a' = s t') (h : s u * a = s t)
    (hu : u' ∉ 𝔮) (hc : c ∉ 𝔮) (ht : t ∉ 𝔮) : t' ∉ 𝔮 := fun m => q.mul_notMem (q.mul_notMem hu hc) ht <| (𝔮.sub_mem_iff_left (𝔮.mul_mem_left u m)).1 <| le <| by
  simp only [RingHom.mem_ker, map_sub, map_mul, ← h, ← h', e]; ring
theorem coeff_one_fix (f : R →+* R) (T : M) : f ((1 : R[M]).coeff T) = (1 : R[M]).coeff T := by simp [one_def, Finsupp.single_apply]
end

theorem w_mem_ker_comp_forgetW {k} (f : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] PlainUniversalRingEmpty (OO W) D k) : (uP _ D Empty n).w ∈ RingHom.ker (f.comp (noW _ D n)) :=
  congrArg (fun P : Pl D Empty n (PlainUniversalRingEmpty (OO W) D k) => P.w) (map_comp_forgetW f)
theorem free_one (T) : FrameFree ((1 : X.Poly n S).coeff T) := coeff_one_fix (forgetFrame (OO W) D n).toRingHom T
theorem unitAt_one (q : 𝔭.IsPrime) : X.UnitAt b 𝔭 (1 : X.Poly n S) := ⟨1, (q.comap _).one_notMem, 1, (q.comap _).one_notMem, fun γ => by
  obtain ⟨_, _, o⟩ := γ.comp.on
  have : γ.ev 1 = γ.x 1 * γ.val 1 := lin_single (x := γ.x) (v := fun T : X.polys n S => γ.val T.1) 1 1
  simp [this, ThetaCoefficients.val_one o.has]⟩

theorem High.sheet (H : High n b S X) (sm : X.Smooth n b S 𝔭) (pos : 0 < m) {g} {a : X.OperatorForm n S} (f : X.IsForm b m 𝔭 g a) (dp : S.IsDeep)
    (L : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (LocalAtP.sheet X.𝔜 S n))) (_ : IsNoetherianRing (_ ⧸ onC X.V S m n b)) {θ : X.Ops n S → _}
    (th : ∀ T, (X.𝔱.fr n S).IsLetter T → (X.𝔱.fr n S).Th (RankInduction₂.hecke (LocalAtP.sheet X.𝔜 S n)) T (θ T) (θ 1)) :
    Coef ((LocalAtP.sheet X.𝔜 S n).comap (plainToLadder _ D n)) (fun T => plainDataHom _ D n (θ T)) ∧ ∃ u ∉ overK 𝔭, ∀ T ∈ X.Z n S,
      u * (a T * plainDataHom _ D n (θ 1) - plainDataHom _ D n (θ T) * a 1) ∈ onC X.V S m n b ⊔ .span {(uP _ D Empty n).w} := by
  constructor
  · refine ⟨le_sup_left.trans (JetComparison.parallelIdeal_le_comap_locus H.unob JetComparison.std_nil), ?_⟩
    have k (r) : plainDataHom _ D n r ∈ (LocalAtP.sheet X.𝔜 S n).comap (plainToLadder _ D n) ↔ r ∈ RankInduction₂.hecke (LocalAtP.sheet X.𝔜 S n) := by rw [Ideal.mem_comap, plainToLadder_dataP]; rfl
    have q : ((LocalAtP.sheet X.𝔜 S n).comap (plainToLadder _ D n)).IsPrime := (H.unob.nice (H.unob.at_of_std JetComparison.std_nil)).prime.comap _
    generalize (LocalAtP.sheet X.𝔜 S n).comap (plainToLadder _ D n) = J at k q
    obtain ⟨K, _, y, rfl⟩ : ∃ (K : Type) (_ : Field K) (y : _ →+* K), RingHom.ker y = J := ⟨J.ResidueField, inferInstance, algebraMap _ _, J.ker_algebraMap_residueField⟩
    obtain ⟨φ, e⟩ := ParallelLoci.RegularCompressions.exists_gen (g := y.comp (plainDataHom (OO W) D n).toRingHom) (Ideal.ext k)
    obtain ⟨_, _, o⟩ := L.line
    have has := o.has.map φ
    rw [e] at has
    refine ⟨K, _, inferInstance, y, .ord, 0, _, rfl, Ne.isUnit fun z => L.char ((k _).1 (by rwa [RingHom.mem_ker, map_natCast, map_natCast])), has, fun T h => ?_⟩
    have e (r) : φ (RankInduction₂.gen _ r) = y (plainDataHom _ D n r) := RingHom.congr_fun e r
    rw [← e, ← e, ← th T (H.letter T h)]; exact φ.map_mul _ _
  have q : (overK 𝔭).IsPrime := sm.prime.comap _
  obtain ⟨u, hu, h⟩ := LocalRingUniversalProperty.uniform (K := onC X.V S m n b) (J := X.C n b 1 S) (J' := .span {(uP _ D Empty n).w}) q fun r h => by
    obtain ⟨u, hu, s, e⟩ := sm.flat m r h
    obtain ⟨v, hv, c⟩ := sm.cut m
    exact (LocalRingUniversalProperty.sat_sup q).2 ⟨v * u, q.mul_notMem hv hu, v * s, LocalRingUniversalProperty.of_eq (c _ e)⟩
  refine ⟨u, hu, fun T m => h _ ?_⟩
  rw [H.plain, H.ribbonData.one, Ideal.mem_comap, map_sub, map_mul, map_mul, plainToLadder_dataP, plainToLadder_dataP]
  exact H.thU sm pos f (JetComparison.mem_polys m) _ _ (ThetaCoefficients.th_mono dp L H.line (Ideal.comap_mono (JetComparison.sheet_le H.unob)) H.letter (JetComparison.mem_polys m) (th T (H.letter T m)))

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : Purity₃.ZetaOperatorFamily X.𝔱}
open MonoidAlgebra (mapRingHom)

instance {C : Cut n} (x : Point 𝔷 S C b' b m 𝔭 J) : Nontrivial x.Q := x.ε.domain_nontrivial

namespace Point
variable {C : Cut n} (x : Point 𝔷 S C b' b m 𝔭 J) (H' : High n b' S X) (sm' : X.Smooth n b' S 𝔭) (pos : 0 < m) {g' : X.Poly n S} {a' : X.OperatorForm n S} (f' : X.IsForm b' m 𝔭 g' a')
include H' sm' pos f'

theorem factor_other : Factor 𝔷 x.x (fun T => subSolutionHom _ D n C.c' _ (noW _ D _ (plainDataHom _ D _ (x.θ T)))) a' := by
  obtain ⟨k, u⟩ := H'.form sm' pos f' x.le x.whole
  obtain ⟨c, h⟩ := exists_wrap_eq_of_isUnit_lin k u
  obtain ⟨F, m⟩ := x.P.left (mapRingHom _ x.x g')
  exact (x.dvd _ m c a' h).1

theorem factor_subP_of_enclosed_form (z : C.c = 0) (H : High C.k b S X) {𝔮} (sub : 𝔭.comap (subSolutionHom _ D n C.c C.k) = 𝔮) (sm : X.Smooth C.k b S 𝔮) {g} {a : X.OperatorForm C.k S} (f : X.IsForm b m 𝔮 g a)
    (free : ∀ T, FrameFree (g.coeff T)) : subSolutionHom _ D n C.c C.k (a 1) ∉ overK 𝔭 ∧ ∃ F : X.Poly n S, (∀ T, FrameFree (F.coeff T)) ∧ X.UnitAt b' 𝔭 F ∧
      ∀ g' a', X.IsForm b' m 𝔭 (F * g' * F) a' → Factor 𝔷 x.x (subSolutionHom _ D n C.c C.k ∘ a) a' := by
  have q : (overK 𝔭).IsPrime := sm'.prime.comap _
  have sub : (overK 𝔭).comap (subSolutionHom _ D n C.c C.k) = overK 𝔮 := by rw [Ideal.comap_comapₐ, LocalAtP.NearRatio.toK_comp_subSolutionHom (Summands₂.cut_le C), ← Ideal.comap_comapₐ, sub]
  have sp := (x.ours z).2
  obtain ⟨c, hc, F, hF, m⟩ := x.P.exists_free (q.comap _) ((forgetFrame (OO W) D n).toRingHom.eqLocus (.id _)) x.free (subSolutionHom _ D n C.c C.k).toRingHom g
    fun T => (forgetFrame_sub (Summands₂.cut_le C) _).trans (congrArg _ (free T))
  refine ⟨fun h => f.one (sub.le h), F, hF, (H'.unitAt_iff sm' pos f').2 fun h => ?_, fun g' a' f' => ?_⟩
  · have e := congrArg x.ε (x.P.eq_smul m)
    have t' := H'.num sm' pos f' x.whole.th F
    have t := H.num sm pos f sp.th g
    have ne := (H.unitAt_iff sm pos f).1 f.unit
    rw [x.ε.map_mul] at e
    exact unit_aux q (x.ε.comp x.x) x.le e t' t f'.one hc (fun h => ne (sub.le h)) h
  obtain ⟨k', u⟩ := H'.form sm' pos f' x.le x.whole
  obtain ⟨K, h'⟩ := exists_wrap_eq_of_isUnit_lin k' u
  obtain ⟨E, m⟩ := x.P.enclose m g'
  obtain ⟨K', h⟩ := wrap_mul (H.form sm pos f (fun _ h => sub.le (x.le h)) sp).1 (.of_map x.ε _ (Ne.isUnit fun h => f.one (sub.le (x.le h)))) K E
  exact (x.dvd _ m K a' h').2 _ K' h
end Point

namespace IsZetaOperatorOfKind
variable {κ : 𝔷.Kind} {ζ : MC.OperatorMeasure X.𝔱.𝔫} {k : Kind (OO W) D} (M : IsZetaOperatorOfKind 𝔷 κ ζ k) (ok : X.Ok)
include M ok

theorem bounded : X.Bounded ζ k := fun s => by
  filter_upwards [high_le far_isLevel, M.reg, coef_form ok s] with S ⟨_, dp⟩ reg c T le pr
  have l : 𝔷.X κ ⊔ S ≤ T := M.lev ▸ le.1
  rw [M.letter]
  exact ⟨M.mem dp l (reg T le.1 pr), fun m pos a B _ _ x f => M.exists_meas dp l (reg T le.1 pr) (c m pos a f) x⟩

theorem faces (inp : Purity₃.Input X.𝔜 𝔷) (main : X.Main ζ k) : X.Faces ζ k := by
  intro n b s m pos
  have both (σ b') (e : (Cut.half n σ).c + b = b') (s' : IsSeg D 0 (n + n + 1) b') (s₁ : IsSeg D (Cut.half n σ).c n b) : ∀ᶠ S in high A,
      X.Smooth _ b' S (X.B.Z 0 n b S) → High (n + n + 1) b' S X ∧
      Nonempty (Point 𝔷 S (.half n σ) b' b m (X.B.Z 0 n b S) (onC X.V S m _ b' ⊔ .span {(uP _ D Empty (n + n + 1)).t ⟨n, by omega⟩})) ∧
      ∀ {g} {a' : X.OperatorForm _ S}, X.IsForm b' m (X.B.Z 0 n b S) g a' → Coef (X.C _ b' m S) a' ∧ Rat.Near (X.B.Z 0 n b S) fun _ z => JetComparison.AdmissibleNeighbourhood ζ k b' m a' z := by
    subst e
    filter_upwards [isHigh ok s', exists_point M.alph ok inp s' s₁ pos, CompressionFaces.exists_ribbon ok s σ s', CompressionFaces.exists_lift ok.under s σ, coef_form ok s',
      JetComparison.eventually_near_fair ok s' pos (M.bounded ok) main, JetComparison.spot ok (isPar_z s) (@fun S => Lo.z_core (S := S))] with S H pt r l c fair spot sm
    exact ⟨H, pt (r sm) l, fun f => ⟨c m pos _ ⟨_, f.mono sm.ge⟩, fair (spot sm) ⟨_, f⟩⟩⟩
  filter_upwards [both true b (zero_add b) (JetComparison.seg_left s) s, both false (n + 1 + b) rfl (JetComparison.seg_right s) { s with start := s.len }, high_le far_isLevel, M.reg, coef_form ok s,
    isHigh ok s, ok.smooth s, high_le (X.B.sub_Z s), JetComparison.eventually_near_fair ok s pos (M.bounded ok) main, JetComparison.spot ok (Lo.par_blk (n := n) (b := b)) (@fun S => Lo.blk_core (S := S)), ok.line 0 n (n + 1),
    ok.ribbon s, ok.exists_pair s] with S h₁ h₂ ⟨_, dp⟩ reg c H ⟨sm, sm'⟩ sub fair spot L ribbonData pair a ⟨g, f, free⟩
  have fair := fair (spot sm) ⟨g, f⟩
  constructor
  · rintro a' ⟨g', f'⟩
    have sm' := sm' _ (.tail _ (.head _))
    obtain ⟨H', ⟨x⟩, h⟩ := h₂ sm'
    rw [JetComparison.locus_nil] at L
    obtain ⟨c₀, u, hu, same⟩ := H.sheet sm pos f dp L (ribbonData.2 m).1 x.th
    exact M.face dp reg sm'.prime sub fair (h f').2 c₀ (h f').1 (if_neg (by omega)) x.other x.ge (x.factor_other H' sm' pos f') x.cut x.one
      ⟨u, hu, fun T h => sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 (w_mem_ker_comp_forgetW (subSolutionHom (OO W) D (n + n + 1) 0 n))) _ (same T h)⟩
  have sm' := sm' _ (.head _)
  obtain ⟨H', ⟨x⟩, h⟩ := h₁ sm'
  obtain ⟨_, _, _, f₀, -⟩ := pair m pos 1 free_one (unitAt_one sm'.prime)
  obtain ⟨one, F, hF, un, dv⟩ := x.factor_subP_of_enclosed_form H' sm' pos f₀ rfl H sub sm f free
  exact ⟨F, hF, un, fun g' a' f' => M.face dp reg sm'.prime sub fair (h f').2 (c m pos a ⟨g, f⟩) (h f').1 (if_pos rfl) (x.ours rfl).1 x.ge (dv g' a' f') x.cut one
    ⟨_, f.one, fun _ _ => by rw [sub_self, mul_zero]; exact zero_mem _⟩⟩
end IsZetaOperatorOfKind

end ArtinAllFields.EF.Rat.CompressionFaces
