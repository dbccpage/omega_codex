import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.PatchLimit
import Gln.GaussianModel.ArthurParameters.Tower.Matching.Means
import Gln.GaussianModel.Ramanujan.Averaging.Corner

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator

noncomputable section

variable {k K A : Type} [Field k] [Field K] [Algebra k K] [Fintype A] {P : Variety k} [P.Projective] {C D : LenCat K} (M : Mean A C D) {p : ℕ} [Fact p.Prime]
  [P.Integral] {r n : ℕ} {𝔏 : (base k r).Alg} {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω}
  [𝒞.Invariant Γ] {B : P.Params} [B.Good π.I] {R : Roots B} {β : B.generic.CMBound} {b : ℕ} {d : P.Point → P.Mod → ℝ} {w : ℝ}
  (L : A → Lifts π 𝒞 R 𝔏 β b d w C) (G : Graph (horizontal B π.I) n) {N₁ N₂ N₃ : Spectator.Sheaf 𝔏} {u : N₁ ⟶ N₂} {v : N₂ ⟶ N₃}

section

variable {S : Type*} [Category S] (Φ : S ⥤ P.Sheaf C) {a : Fin R.s → K} (h : ∀ N, R.OnFibre π.I a (Φ.obj N))

@[reducible] def spreadF : S ⥤ (R.stage n).Sheaf C where
  obj N := (h N).spread G
  map f := (h _).spreadMap G (h _) (Φ.map f)
  map_id N := by rw [Φ.map_id]; rfl
  map_comp u v := by rw [Φ.map_comp]; rfl

instance [Preadditive S] [Φ.Additive] : (spreadF G Φ h).Additive := ⟨(congrArg ((h _).spreadMap G (h _)) Φ.map_add).trans rfl⟩

omit [B.Good π.I]

theorem spreadF_scalar {N} {u : N ⟶ N} {c : K} (e : Φ.map u = c • 𝟙 _) : (spreadF G Φ h).map u = c • 𝟙 _ :=
  (congrArg ((h _).spreadMap G (h _)) e).trans rfl

theorem leftExact_spreadF {L N Q} {u : L ⟶ N} {v : N ⟶ Q} (e : Mono (Φ.map u) ∧ Lift.Exact (Φ.map u) (Φ.map v)) :
    Mono ((spreadF G Φ h).map u) ∧ Lift.Exact ((spreadF G Φ h).map u) ((spreadF G Φ h).map v) := leftExact_iff.2 fun g => leftExact_iff.1 e (R.δ G g)

theorem spread_square {E F F' H : P.Sheaf C} {e : R.OnFibre π.I a E} {f : R.OnFibre π.I a F} {f' : R.OnFibre π.I a F'} {h : R.OnFibre π.I a H} {u v u' v'}
    (w : u ≫ v = u' ≫ v') : e.spreadMap G f u ≫ f.spreadMap G h v = e.spreadMap G f' u' ≫ f'.spreadMap G h v' :=
  GrMod.hom_ext fun g => GrMod.congr_app w (R.δ G g)

end

@[reducible] def arcs (N : Spectator.Sheaf 𝔏) (a : A) : Lifted C R π 𝒞 := lifted (L a) N

@[reducible] def arcMap (u : N₁ ⟶ N₂) (a) : (arcs L N₁ a).sheaf G ⟶ (arcs L N₂ a).sheaf G := (spreadF G (formal (L a)) fun N => (arcs L N a).onFibre).map u

@[reducible] def corners : Spectator.Sheaf 𝔏 ⥤ (R.stage n).Sheaf D where
  obj N := corner M (arcs L N) G
  map u := M.hom (arcMap L G u)
  map_id N := hom_id M fun a => (spreadF G (formal (L a)) fun N => (arcs L N a).onFibre).map_id N
  map_comp u v := hom_comp M fun a => (spreadF G (formal (L a)) fun N => (arcs L N a).onFibre).map_comp u v

instance : (corners M L G).Additive := ⟨hom_add M fun a => (spreadF G (formal (L a)) fun N => (arcs L N a).onFibre).map_add⟩

theorem corners_smul (N) (c : k) : (corners M L G).map (c • 𝟙 N) = algebraMap k K c • 𝟙 _ :=
  hom_scalar M fun a => spreadF_scalar G (formal (L a)) (fun N => (arcs L N a).onFibre) <|
    (congrArg (satMap _) (GrMod.hom_ext (g := algebraMap k K c • 𝟙 _) ((L a).scalar N c))).trans (by simp)

theorem scalar_corners (N) : Scalar K ((corners M L G).obj N) := scalar_mean M fun a => (arcs L N a).onFibre.scalar_spread G

theorem lies_corners (N) : R.Lies G ((corners M L G).obj N).el := .mean _ fun a => (arcs L N a).onFibre.lies G

theorem leftExact_mono (h : Sheaf.LeftExact .univ u v) (S) : Sheaf.LeftExact S u v := ⟨h.zero, fun j _ => h.inj j trivial, fun j _ => h.exact j trivial⟩

theorem leftExact_corners (h : Sheaf.LeftExact .univ u v) : Mono ((corners M L G).map u) ∧ Lift.Exact ((corners M L G).map u) ((corners M L G).map v) :=
  leftExact_hom M fun a => leftExact_spreadF G (formal (L a)) (fun N => (arcs L N a).onFibre) (leftExact_formal (L a) (leftExact_mono h _))

omit [P.Projective] [P.Integral] in
theorem isMap_mean {X : Variety k} [X.Projective] {f : Variety.Map X P} {Q} {c c' : A → π.ColChart 𝒞 f C} (h h') (u : ∀ a, (c a).M ⟶ (c' a).M)
    (w : ∀ a B, (c a).e B ≫ u a = u a ≫ (c' a).e B) : (M.chart Q c h).IsMap (M.chart Q c' h') (M.hom u) :=
  ⟨1, (one_smul ..).ge, le_refl Q.J, fun g B => by rw [one_smul]; exact GrMod.congr_app (hom_square M (w · B)) g⟩

theorem isHom_mean {l l' : A → Lifted C R π 𝒞} (h : ∀ a, (l a).E.OnGeneric B β) (h' : ∀ a, (l' a).E.OnGeneric B β)
    (u : ∀ a, (l a).sheaf G ⟶ (l' a).sheaf G) (w : ∀ Q a, ∃ v : ((l a).chart G Q).M ⟶ ((l' a).chart G Q).M, u a ≫ (l' a).jet G Q = (l a).jet G Q ≫ v ∧
      ∀ B, ((l a).chart G Q).e B ≫ v = v ≫ ((l' a).chart G Q).e B) : (cornerAtlas M G h).IsHom (cornerAtlas M G h') (M.hom u) := fun Q => by
  choose v square comm using w Q
  exact (congrArg _ (hom_square M square)).mpr ((knows_cornerJet M G h Q).comp (isMap_mean M (Q := Q) (fun _ => rfl) (fun _ => rfl) v comm))

theorem exists_chartMap (L : Lifts π 𝒞 R 𝔏 β b d w C) (u : N₁ ⟶ N₂) (Q) : ∃ v : ((lifted L N₁).chart G Q).M ⟶ ((lifted L N₂).chart G Q).M,
    (spreadF G (formal L) fun N => (lifted L N).onFibre).map u ≫ (lifted L N₂).jet G Q = (lifted L N₁).jet G Q ≫ v ∧
      ∀ B, ((lifted L N₁).chart G Q).e B ≫ v = v ≫ ((lifted L N₂).chart G Q).e B :=
  ⟨((lifted L N₁).onFibre_sec Q).spreadMap G ((lifted L N₂).onFibre_sec Q) ((L.E.map u).sec (onPatch Q).V),
    spread_square G (e := (lifted L N₁).onFibre) (f := (lifted L N₂).onFibre) (f' := (lifted L N₁).onFibre_sec Q) (h := (lifted L N₂).onFibre_sec Q)
      (((lifted L N₂).saturated (onPatch Q)).satMap_jet (P.O.toQuot Q.J) ((lifted L N₁).saturated (onPatch Q)) (L.E.map u)),
    fun B => spread_square G (e := (lifted L N₁).onFibre_sec Q) (f := (lifted L N₁).onFibre_sec Q) (f' := (lifted L N₂).onFibre_sec Q)
      (h := (lifted L N₂).onFibre_sec Q) (L.natural u (onPatch Q) B)⟩

theorem isHom_corners (u : N₁ ⟶ N₂) : (cornerAtlas M (l := arcs L N₁) G fun a => (L a).generic N₁).IsHom
    (cornerAtlas M (l := arcs L N₂) G fun a => (L a).generic N₂) ((corners M L G).map u) :=
  isHom_mean M G _ _ (arcMap L G u) fun Q a => exists_chartMap G (L a) u Q

variable (R β 𝒞 𝔏 b d) in
theorem exists_splitting [Symmetric R] (F : P.Frames p π.I) {z : (R.stage n).Point} (hz : (R.toBase n).pt z ∈ horizontal B π.I) :
    ∃ σ : (R.stage n).Form, σ.val ∉ z.ideal ∧ ∀ {K A : Type} [Field K] [Algebra k K] [Fintype A] {C D : LenCat K} {w} (M : Mean A C D)
      (L : A → Lifts π 𝒞 R 𝔏 β b d w C) {D' : ℕ → LenCat K} (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ P.dim)⁻¹) {N₁ N₂ N₃} {u : N₁ ⟶ N₂} {v : N₂ ⟶ N₃}
      {S : Type} [Ring S] (U : LenCat.ultra (Filter.hyperfilter ℕ) D' ⥤ ModuleCat.{0} S) (_ : U.Additive) (_ : PreservesFiniteLimits U)
      (_ : PreservesFiniteColimits U), Sheaf.Short .univ u v →
      HasSection (modMap U ((F.theta (R.toBase n) T).map ((corners M L G).map v))).hom σ.val := by
  obtain ⟨σ, out, split⟩ := exists_section β π.I hz
  obtain ⟨i, unit⟩ := Average.Corner.frame_covers F _ hz.1
  let s : P.Form := ⟨_, _, Average.Corner.frame_mem F i⟩
  refine ⟨(R.toBase n).form s * (R.toBase n).form σ, z.isPrime.mul_notMem (mt (Map.mem_pt _ s.mem).2 unit) (mt (Map.mem_pt _ σ.mem).2 out),
    fun {K _ _ _ _ _ D _} M L D' T N₁ N₂ N₃ u v S _ U _ _ _ h => ?_⟩
  have key {D' : LenCat K} {Θ} {V : LenFunctor K D D' 1} (sim : Theta.Similar Θ (mapCoefficientsFunctor _ V.toFunctor) ((R.toBase n).deg F.a) ((R.toBase n).ring (F.s i)))
      (U : D' ⥤ ModuleCat.{0} S) (_ : U.Additive) (_ : PreservesFiniteLimits U) (_ : PreservesFiniteColimits U) :
      HasSection (modMap U (Θ.map ((corners M L G).map v))).hom ((R.toBase n).ring (F.s i) * (R.toBase n).ring σ.val) :=
    .similar sim (map_add (R.toBase n).deg .. ▸ (R.toBase n).map_mem s.mem) <| hasSection_mean M V.toFunctor U fun a =>
      .spread _ G (L a).inj (lifted (L a) N₂).onFibre (lifted (L a) N₃).onFibre (split (onto (L a) ⟨leftExact_mono h.1 _, fun j _ => h.onto j trivial⟩) _)
  exact key (D' := .ultra _ D') (F.similar (R.toBase n) T i).some U ‹_› ‹_› ‹_›

end

end ArthurParameters.Tower.Match
