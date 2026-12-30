import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.FormDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CommonPoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CompressionSpecialization
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.SummandMaps
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Gluing
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.ThetaNonZeroDivisor
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Edge
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}

theorem High.special_at (H : High n b S X) {𝔞 : Purity₃.LevelAlphabet X.𝔱 S} (hZ : X.Z n S = 𝔞.set n) (r : Purity₃.Ready X.𝔱 A (X.𝔜.pt 0 n) S) {𝔦} (N : RankInduction₂.Nice (X.Y n b S) 𝔦 (X.𝔜.pt 0 n))
    (reg : Nonempty (Regular 𝔞 (X.𝔜.pt 0 n) b (galois X.V (X.𝔜.pt 0 n) b S m) 𝔦)) {Q K : Type} [CommRing Q] [Field K] (x : 𝒰 (OO W) D.K n →+* Q) (ε : Q →+* K) [IsLocalHom ε]
    (k : galois X.V (X.𝔜.pt 0 n) b S m ≤ RingHom.ker x) {s} (es : ε.comp x = s) (ks : RingHom.ker s = 𝔦) {g v θ} (c : 𝔞.Cuts (X.𝔱.crit n b S) g v) (eg : ∀ r, g r = x (RankInduction₂.data _ _ n r))
    (th : 𝔞.IsTheta (X.𝔜.pt 0 n) s θ) (eθ : ε ∘ v = θ) : Special b m X (x.comp (plainToLadder _ D n).toRingHom) ε v := by
  subst es eθ
  obtain ⟨U, R, y, j, _, val, γ, inj, rfl, pt, ker, has, comp, th'⟩ := reg
  obtain ⟨i, e⟩ := germ_lift γ x k fun u h => .of_map ε _ (Ne.isUnit fun z => h (ks.le z))
  obtain rfl : i.comp y = x := RingHom.ext e
  obtain rfl : g = i.comp (y.comp (RankInduction₂.data _ _ n).toRingHom) := RingHom.ext eg
  obtain ⟨e, o, su⟩ := c
  have := comp.pt.art
  have nil (a b) (h : residue _ (j a) = residue _ (j b)) : ε (i a) = ε (i b) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub] at h ⊢
    exact ((((IsNilpotent.map_iff inj).1 (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((residue_eq_zero_iff _).1 h))).map i).map ε).eq_zero
  rw [← hZ] at comp su
  rw [← show (plainToLadder (OO W) D n).toRingHom.comp (plainDataHom _ D n).toRingHom = (RankInduction₂.data _ _ n).toRingHom from RingHom.ext plainToLadder_dataP, ← RingHom.comp_assoc] at comp
  rw [RingHom.comp_assoc]
  refine H.special ⟨R, (j.comp y).comp (plainToLadder _ D n).toRingHom, j ∘ val, by rw [← Ideal.comap_comap, pt]; rfl, by rw [← RingHom.comap_ker, ker, H.plain]; rfl, comp⟩
    inj (RingHom.comp_assoc ..) rfl has i ε o su nil fun T h => ?_
  rw [Ctx.polys, hZ] at h
  obtain ⟨a, c, ne, t⟩ := ParallelLoci.RegularCompressions.exists_thetaValue r N h
  have k := nil (y c * val T) (y a)
  simp only [RingHom.map_mul] at k
  exact mul_left_cancel₀ (a := ε (i (y c))) (fun z => ne (ks.le z)) ((k (th' T h a c t)).trans (th T h a c t).symm)

variable [Algebra (ArtinSoluble.L.Op.Witt p) W]

structure Point (𝔷 : Purity₃.ZetaOperatorFamily X.𝔱) (S : D.K.Lev) (C : Cut n) (b' b m : ℕ) (𝔭 I : Ideal (PlainUniversalRingEmpty (OO W) D n)) where
  (Q K : Type)
  [ring : CommRing Q] [field : Field K]
  x : PlainUniversalRingEmpty (OO W) D n →+* Q
  ε : Q →+* K
  [loc : IsLocalHom ε]
  v' : X.Ops n S → Q
  v : X.Ops C.k S → Q
  θ : X.Ops C.k' S → 𝕋 (OO W) D.K C.k'
  d : C.𝕋₃ (OO W) D.K →+* PlainUniversalRingEmpty (OO W) D n
  P : Partners (x.comp d) ((overK 𝔭).comap d) (fun T : X.polys n S => v' T.1) fun T : X.polys C.k S => v T.1
  free : ∀ r, forgetFrame _ D n (d r) = d r
  le : RingHom.ker (ε.comp x) ≤ overK 𝔭
  ge : X.C n b' m S ≤ RingHom.ker x
  cut : ∃ f ∉ overK 𝔭, ∀ r, x r = 0 → f * r ∈ I
  whole : Special b' m X x ε v'
  ours : C.c = 0 → X.C C.k b m S ≤ RingHom.ker (x.comp (subSolutionHom _ D n C.c C.k).toRingHom) ∧ Special b m X (x.comp (subSolutionHom _ D n C.c C.k).toRingHom) ε v
  other : ∀ r, plainToLadder _ D _ r ∈ Cond.locus {} (X.𝔜.pt C.c' C.k') S → x (subSolutionHom _ D n C.c' _ (noW _ D _ r)) = 0
  one : subSolutionHom _ D n C.c' _ (noW _ D _ (plainDataHom _ D _ (θ 1))) ∉ overK 𝔭
  th : ∀ T, (X.𝔱.fr C.k' S).IsLetter T → (X.𝔱.fr C.k' S).Th (RankInduction₂.hecke (Cond.locus {} (X.𝔜.pt C.c' C.k') S)) T (θ T) (θ 1)
  dvd : ∀ z ∈ P.H, ∀ (c) (a' : X.OperatorForm n S), (∀ T, wrap (v' ·.1) c z.1 T = x (a' T.1)) →
    Factor 𝔷 x (fun T => subSolutionHom _ D n C.c' _ (noW _ D _ (plainDataHom _ D _ (θ T)))) a' ∧
    ∀ (a : X.Ops C.k S → _) (c'), (∀ T, wrap (v ·.1) c z.2 T = c' * x (a T.1)) → Factor 𝔷 x a a'
attribute [instance] Point.ring Point.field Point.loc

variable {𝔷 : Purity₃.ZetaOperatorFamily X.𝔱} (hZ : X.Z = fun n S => (𝔷.zetaAlphabet true S).set n) {C : Cut n}
include hZ

theorem exists_partners {𝔶 𝔦} {u : 𝔷.Units n S} (E : (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦) {a : (𝔷.zetaAlphabet true S).Arc 𝔶 b C 𝔦} (rd : Purity₃.ZetaOperatorFamily.Reads u a)
    {𝔮 : Ideal (C.𝕋₃ (OO W) D.K)} (pr : 𝔮.IsPrime) (le : 𝔦.comap (C.data₃ _ _) ≤ 𝔮) {θ}
    (o : Other (S := S) 𝔷 (RankInduction₂.hecke (Cond.locus {} (RankInduction₂.summand 𝔶 C.c' C.k') S)) (𝔮.comap (C.in₂ _ _)) θ) {Q : Type} [CommRing Q] (x : PlainUniversalRingEmpty (OO W) D n →+* Q) {j : a.R →+* Q}
    (d : C.𝕋₃ (OO W) D.K →+* PlainUniversalRingEmpty (OO W) D n) (_ : IsLocalHom d) (e : j.comp a.g = x.comp d) (t : X.Ops C.k' S → _) (et : ∀ T, x (t T) = x (d (C.in₂ _ _ (θ T)))) :
    ∃ P : Partners (x.comp d) 𝔮 (fun T : X.polys n S => (j ∘ a.val) T.1) fun T : X.polys C.k S => (j ∘ a.val₁) T.1,
      ∀ z ∈ P.H, ∀ (c) (a' : X.OperatorForm n S), (∀ T, wrap ((j ∘ a.val) ·.1) c z.1 T = x (a' T.1)) → Factor 𝔷 x t a' ∧
        ∀ (a₁ : X.Ops C.k S → _) (c'), (∀ T, wrap ((j ∘ a.val₁) ·.1) c z.2 T = c' * x (a₁ T.1)) → Factor 𝔷 x a₁ a' := by
  obtain ⟨𝔱, Z, B₀, 𝔜, V⟩ := X
  change Purity₃.ZetaOperatorFamily 𝔱 at 𝔷
  obtain rfl : Z = fun n S => (Purity₃.ZetaOperatorFamily.zetaAlphabet (𝔱 := 𝔱) 𝔷 true S).set n := hZ
  obtain ⟨Γ, H⟩ := exists_glue E rd pr le o
  have un (r) (h : r ∉ 𝔮) : IsUnit (x.comp d r) := by
    rw [← e]; exact ((residue_ne_zero_iff_isUnit _).1 fun z => h (le (a.ker_s.le ((a.ov r).symm.trans z)))).map j
  obtain ⟨P, pair⟩ := Γ.partners j e un
  refine ⟨P, fun z hz c a' h => ?_⟩
  have key (f : (𝔱.fr C.k S).Ops 𝔱.𝔫 → Q) (hf : ∀ T, wrap ((j ∘ a.val₁) ·.1) c z.2 T = f T.1) (B : Type) [CommRing B] [IsCNL B] (π : PlainUniversalRingEmpty (OO W) D n →+* B) (i : B →+* Q)
      [IsLocalHom π] (inj : Function.Injective i) (ex : i.comp π = x) := H B Q (π.comp d) i (fun T => x (a' T)) f inferInstance
    (by rw [← RingHom.ker_comp_of_injective _ inj, ← RingHom.comp_assoc, ex, ← e]; exact fun r z => (congrArg j z).trans j.map_zero) (by subst ex; exact un)
    (by rw [← RingHom.comp_assoc, ex]; convert pair z hz c using 1; exacts [(funext h).symm, (funext hf).symm])
  refine ⟨fun B _ _ π i _ inj ex κ T l r μ μ' h h' => ?_, fun a₁ c' hf B _ _ π i _ inj ex κ T l r μ μ' h h' => ?_⟩
  · exact key (Subtype.val.extend _ 0) (fun T => (Subtype.val_injective.extend_apply _ _ T).symm) B π i inj ex κ T l r μ μ' (fun _ => by rw [h', ← ex]; rfl)
      (.inr fun _ => inj (by rw [h]; subst ex; exact et _))
  · exact key (fun T => c' * x (a₁ T)) hf B π i inj ex κ T l r μ μ' (fun _ => by rw [h', ← ex]; rfl) (.inl ⟨c', fun _ => by rw [h, ← ex]; rfl⟩)

theorem exists_point (ok : X.Ok) (inp : Purity₃.Input X.𝔜 𝔷) (s : IsSeg D 0 n (C.c + b)) (s₁ : IsSeg D C.c C.k b) (pos : 0 < m) : ∀ᶠ S in high A,
    letI 𝔦 := (edgeDivisor D (C.c + b) C.edge).locus (X.𝔜.pt 0 n) S; letI 𝔶 := RankInduction₂.summand (X.𝔜.pt 0 n) C.c' C.k'; ∀ {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} {I : ℕ → Ideal (PlainUniversalRingEmpty (OO W) D n)},
    (∃ G, IsRibbon (uS _ D.K _).w G 𝔦 ∧ FlatAt (uS _ D.K _).w (galois X.V (X.𝔜.pt 0 _) (C.c + b) S) 𝔦 ∧ ∀ m,
      galois X.V (X.𝔜.pt 0 _) (C.c + b) S m ⊔ RankInduction₂.tIdeal _ D _ {C.edge} ≤ G m ∧ galois X.V (X.𝔜.pt C.c C.k) b S m ≤ (G m).comap (C.constituentSubMap _ _) ∧
      𝔦.comap (C.other _ _) ≤ (G m).comap (C.other _ _) ∧ ∃ f, toK _ D Empty _ f ∉ 𝔭 ∧ ∀ r, plainToLadder _ D _ r ∈ G m → f * r ∈ I m) →
    (∃ 𝔮 𝔯, Ideal.IsPrime 𝔮 ∧ 𝔦 ≤ 𝔮 ∧ LocalAtP.Lifts 𝔮 𝔭 ∧ RankInduction₂.Inner (Cond.locus {} 𝔶 S) (𝔮.comap (C.other _ _)) 𝔶 ∧ 𝔮.comap (C.other _ _) ≤ 𝔯 ∧
      RankInduction₂.Nice (Cond.locus { zero := .univ } 𝔶 S) 𝔯 𝔶 ∧ (p : 𝒰 (OO W) D.K _) ∉ 𝔯) → Nonempty (Point 𝔷 S C (C.c + b) b m 𝔭 (I m)) := by
  have sb {a n 𝔶} (y : Purity₃.Has X.𝔜 a (n := n) 𝔶) : MC.SimpleBase A 𝔶 := ⟨y.base, by filter_upwards [inp.sheet a n, y.locus_eq Purity₃.std_sheet] with S s e; rwa [e]⟩
  have sbs {a n 𝔶} (y : Purity₃.Has X.𝔜 a (n := n) 𝔶) (c k) (l : c + k ≤ n) := sb (y.summand l)
  have y := Purity₃.has_pt X.𝔜 0 n
  have y₁ := y.summand (Summands₂.cut_le C); have y₂ := y.summand (Summands₂.cut_le' C)
  rw [zero_add] at y₁ y₂
  filter_upwards [isHigh ok s, inp.output.edge C s (by rwa [zero_add]), inp.block _ _ _ s₁, y₁.locus_eq (Purity₃.std_blk (b := b)), y₁.locus_eq Purity₃.std_sheet, y₂.locus_eq Purity₃.std_sheet,
    Purity₃.ZetaOperatorFamily.atEdge C 𝔷 (sbs y) (sb y) b, Purity₃.ZetaOperatorFamily.exists_units C 𝔷 (sbs y) (sb y) b, Purity₃.ZetaOperatorFamily.exists_arc C 𝔷 (sbs y) (sb y) b, exists_other 𝔷 (sbs y₂) (sb y₂), ok.into s₁,
    eventually_imp_distrib_left.2 fun z : C.c = 0 => have s : IsSeg D 0 C.k b := z ▸ s₁; (isHigh ok s).and (inp.output.generic s)]
    with S H E si e e₁ e₂ edge ⟨u, hu⟩ arc other into first 𝔭 I
  have ok' := H.unob.at_of_std (𝔠 := edgeDivisor D (C.c + b) C.edge) (b := C.c + b) ⟨fun _ _ _ => rfl, nofun⟩
  have N := H.unob.nice ok'; have ch := (H.unob.p_mem ok').1
  generalize (edgeDivisor D (C.c + b) C.edge).locus (X.𝔜.pt 0 n) S = 𝔦 at *
  rintro ⟨G, g, fl, h⟩ ⟨𝔮, 𝔯, q, le, (lift : _ = overK 𝔭), r₁, r₂, r₃, r₄⟩
  have N : RankInduction₂.Nice (X.Y n (C.c + b) S) 𝔦 _ := { N with ge := H.ribbonData.one.ge.trans (le_sup_left.trans ((h 1).1.trans g.one.le)) }
  rw [← e] at si
  obtain ⟨a, rd⟩ := arc _ u si E hu
  obtain ⟨θ, o⟩ := other _ _ r₁ r₂ r₃ r₄
  have ⟨ge, ou, ot, f, hf, cut⟩ := h m
  obtain ⟨Q, _, x, j, ε, kx, _, es, ej, eg⟩ := exists_common E (edge _ si E) a H.ribbonData fl pos (H.into m) g (fun m => (h m).1) (by rw [e]; exact (into m).trans (Ideal.comap_mono ou)) ot
  obtain ⟨d, hd, free⟩ := exists_data₃ (O := OO W) (D := D) C
  have ⟨d₀, d₁, d₂⟩ := C.data₃_comp (O := OO W) (D := D)
  have pt : (overK 𝔭).comap d.toRingHom = 𝔮.comap (C.data₃ _ _) := by rw [← lift, ← hd]; rfl
  obtain ⟨P, dvd⟩ := exists_partners hZ E rd (𝔮 := (overK 𝔭).comap d.toRingHom) (pt ▸ q.comap _) (pt ▸ Ideal.comap_mono le) (θ := θ)
    (by rw [pt, Ideal.comap_comapₐ, d₂, ← Ideal.comap_comapₐ]; exact o) (x.comp (plainToLadder _ D n).toRingHom) d.toRingHom ⟨(Ser.isLocalHom_ser d).1⟩ (eg.trans (by rw [← hd]; rfl))
    (fun T => subSolutionHom _ D n C.c' _ (noW _ D _ (plainDataHom _ D _ (θ T)))) fun T => congrArg x <| (plainToLadder_other C _).trans <| by
      rw [plainToLadder_dataP, ← AlgHom.comp_apply, ← d₂, ← hd]; rfl
  have ge := le_sup_left.trans (ge.trans kx.ge)
  refine ⟨Q, _, x.comp (plainToLadder _ D n).toRingHom, ε, j ∘ a.val, j ∘ a.val₁, θ, d.toRingHom, P, DFunLike.congr_fun free, fun r z => lift.le (le (a.ker_s.le (by rw [← es]; exact z))),
    fun r z => ge ((H.plain m).le z), ⟨f, hf, fun r z => cut r (kx.le z)⟩, ?_, fun z => ?_, fun r z => (congrArg x (plainToLadder_other C r)).trans (kx.ge (ot ((E.other_eq.trans e₂).ge z))),
    ?_, e₂ ▸ o.th, dvd⟩
  · exact H.special_at (congrFun₂ hZ _ _) E.whole.1 N (regular_edge E.whole H.ribbonData H.into pos (le_sup_left.trans (le_sup_left.trans (le_sat H.ribbonData.prime))) N ch E.good (edge _ si E).line)
      x ε ge es a.ker_s (ParallelLoci.RegularCompressions.cuts_map a.cuts.1 j) (fun r => (RingHom.congr_fun eg _).trans (congrArg x (DFunLike.congr_fun d₀ r))) a.whole.theta (congrArg (· ∘ a.val) ej)
  · obtain ⟨H, gen⟩ := first z
    have th := a.ours.theta
    rw [Purity₃.LevelAlphabet.IsTheta, e₁, show X.𝔜.pt C.c = X.𝔜.pt 0 by rw [z]] at th
    rw [show (x.comp (plainToLadder _ D n).toRingHom).comp (subSolutionHom _ D n C.c C.k).toRingHom = (x.comp (C.constituentSubMap _ _).toRingHom).comp (plainToLadder _ D _).toRingHom from
      RingHom.ext fun r => congrArg x (plainToLadder_sub (Summands₂.cut_le C) r)]
    have ge : galois X.V (X.𝔜.pt 0 C.k) b S m ≤ RingHom.ker (x.comp (C.constituentSubMap _ _).toRingHom) := fun r h => kx.ge (ou (by rwa [z]))
    exact ⟨fun r z => ge ((H.plain m).le z), H.special_at (congrFun₂ hZ _ _) gen.1 { H.unob.nice (H.unob.at_of_std (Purity₃.std_blk (b := b))) with ge := le_rfl }
      (regular_gen gen H.ribbonData H.into pos) _ ε ge (s := a.s.comp (C.constituentSubMap _ _).toRingHom) (by rw [← es]; rfl)
      (by rw [← RingHom.comap_ker, a.ker_s]; exact E.comap_eq_locus.trans (e.trans (by rw [z]))) (ParallelLoci.RegularCompressions.cuts_map a.cuts.2 j)
      (fun r => (RingHom.congr_fun eg _).trans (congrArg x (DFunLike.congr_fun d₁ r))) th (congrArg (· ∘ a.val₁) ej)⟩
  · rw [← lift, Ideal.mem_comap, plainToLadder_other, plainToLadder_dataP]; exact o.one

end ArtinAllFields.EF.Rat.CompressionFaces
