import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
variable {c k : ℕ} {σ R : Type} [CommRing R] (f : PlainUniversalRingEmpty O D n →ₐ[O] Ser O σ)

def bare (P : Pl D Empty n R) : Pl D Empty n R := { P with c := fun _ _ => ⟨1, 0⟩, j := fun _ => ⟨1, 0⟩ }
def still (P : Pl D Empty n R) : Pl D Empty n R := { P with w := 0 }
variable (O D n) in
def forgetFrame : PlainUniversalRingEmpty O D n →ₐ[O] PlainUniversalRingEmpty O D n := (bare (uP O D Empty n)).hom O

theorem bare_mem {P : Pl D Empty n R} {I : Ideal R} {a} (h : P.co a ∈ I) : (bare P).co a ∈ I := by
  have k (a : ElementCoordinate n) : a.val ⟨1, 0⟩ ∈ I := by cases a <;> simp [ElementCoordinate.val]
  rcases a with (((_ | _ | ⟨_, _, a⟩) | _ | _ | ⟨_, a⟩) | _)
  exacts [h, h, k a, h, h, k a, h]
theorem map_forgetFrame : (uP O D Empty n).map (forgetFrame O D n) = bare (uP O D Empty n) := Pl.map_hom fun a => bare_mem (Pl.uP_mem' a)
theorem map_forgetW : (uP O D Empty n).map (noW O D n) = still (uP O D Empty n) := Pl.map_hom (P := still (uP O D Empty n)) fun a => by
  have := Pl.uP_mem' (O := O) a
  generalize uP O D Empty n = P at this
  rcases a with ((((_ | _) | _ | _) | _ | _ | _) | _)
  · exact zero_mem _
  all_goals exact this

theorem algHom_ext_of_map_universal {f g : PlainUniversalRingEmpty O D n →ₐ[O] Ser O σ} (h : (uP O D Empty n).map f = (uP O D Empty n).map g) : f = g := by rw [← Pl.hom_map f, h, Pl.hom_map]
theorem sub_map (l : c + k ≤ n) : (uP O D Empty k).map (f.comp (subSolutionHom O D n c k)) = ((uP O D Empty n).map f).sub c k := by
  rw [JetLifting.map_comp, LocalAtP.NearRatio.map_subSolutionHom l]
  show Pl.map f.toRingHom _ = (Pl.map f.toRingHom _).sub c k
  rw [Pl.sub_map _ ⟨(Ser.isLocalHom_ser f).1⟩]
theorem map_comp_forgetW : (uP O D Empty n).map (f.comp (noW O D n)) = still ((uP O D Empty n).map f) := by
  rw [JetLifting.map_comp, map_forgetW]
  generalize uP O D Empty n = P
  exact Pl.ext (map_zero f) rfl rfl rfl rfl rfl rfl rfl rfl
theorem forgetFrame_map : (uP O D Empty n).map (f.comp (forgetFrame O D n)) = bare ((uP O D Empty n).map f) := by
  rw [JetLifting.map_comp, map_forgetFrame]
  generalize uP O D Empty n = P
  have k : El.map f (⟨1, 0⟩ : El n _) = ⟨1, 0⟩ := by ext <;> simp [Matrix.one_apply]
  exact Pl.ext rfl rfl rfl (funext₂ fun _ _ => k) rfl rfl (funext fun _ => k) rfl rfl

theorem plainToLadder_dataP (r) : plainToLadder O D n (plainDataHom O D n r) = RankInduction₂.data O D.K n r := DFunLike.congr_fun JetLifting.plainToLadder_data r
theorem plainToLadder_sub (l : c + k ≤ n) (r) : plainToLadder O D n (subSolutionHom O D n c k r) = subMap O D.K n c k (plainToLadder O D k r) := by
  refine DFunLike.congr_fun (algHom_ext_of_map_universal (f := (plainToLadder O D n).comp (subSolutionHom O D n c k)) (g := (subMap O D.K n c k).comp (plainToLadder O D k)) ?_) r
  rw [sub_map _ l, JetLifting.map_comp, JetLifting.map_plainToLadder, JetLifting.map_plainToLadder, JetLifting.map_plain, map_subMap l, JetLifting.plain_sub l]
theorem plainToLadder_other (C : Cut n) (r) : plainToLadder O D n (subSolutionHom O D n C.c' C.k' (noW O D _ r)) = C.other O D.K (plainToLadder O D _ r) := by
  refine DFunLike.congr_fun (algHom_ext_of_map_universal (f := ((plainToLadder O D n).comp (subSolutionHom O D n C.c' C.k')).comp (noW O D _)) (g := (C.other O D.K).comp (plainToLadder O D _)) ?_) r
  rw [map_comp_forgetW, sub_map _ (Summands₂.cut_le' C), JetLifting.map_comp, JetLifting.map_plainToLadder, JetLifting.map_plainToLadder, JetLifting.map_plain, C.map_other, ← JetLifting.plain_sub (Summands₂.cut_le' C)]
  generalize (uS O D.K n).sub C.c' C.k' = P
  rfl

theorem forgetFrame_sub (l : c + k ≤ n) (r) : forgetFrame O D n (subSolutionHom O D n c k r) = subSolutionHom O D n c k (forgetFrame O D k r) := by
  refine DFunLike.congr_fun (algHom_ext_of_map_universal (f := (forgetFrame O D n).comp (subSolutionHom O D n c k)) (g := (subSolutionHom O D n c k).comp (forgetFrame O D k)) ?_) r
  rw [sub_map _ l, forgetFrame_map, map_forgetFrame, LocalAtP.NearRatio.map_subSolutionHom l]
  generalize uP O D Empty n = P
  have e : submatrixElement c k P.t ⟨1, 0⟩ = ⟨1, 0⟩ := El.ext (Matrix.submatrix_one _ (Summands₂.sh_inj l)) (by ext; simp [submatrixElement, blockParameter₂])
  exact Pl.ext rfl rfl rfl (funext₂ fun _ _ => e) rfl rfl (funext fun _ => e) rfl rfl
theorem forgetFrame_noW (r) : forgetFrame O D n (noW O D n r) = noW O D n (forgetFrame O D n r) := by
  refine DFunLike.congr_fun (algHom_ext_of_map_universal (f := (forgetFrame O D n).comp (noW O D n)) (g := (noW O D n).comp (forgetFrame O D n)) ?_) r
  rw [map_comp_forgetW, forgetFrame_map, map_forgetFrame, map_forgetW]; rfl
theorem forgetFrame_data (r) : forgetFrame O D n (plainDataHom O D n r) = plainDataHom O D n r := by
  have : (uT O D.K n).map (plainDataHom O D n) = (uP O D Empty n).dat := Dat.map_hom (RankInduction₂.Rep.dat_mem fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl a))
  have e : (uT O D.K n).map ((forgetFrame O D n).comp (plainDataHom O D n)) = ((uP O D Empty n).map (forgetFrame O D n)).dat :=
    (congrArg (Dat.map (forgetFrame O D n)) this).trans (Sol.dat_map _ (forgetFrame O D n).toRingHom).symm
  rw [← AlgHom.comp_apply, ← Dat.hom_map (.comp _ _), e, map_forgetFrame]; rfl

theorem exists_data₃ (C : Cut n) : ∃ d : C.𝕋₃ O D.K →ₐ[O] PlainUniversalRingEmpty O D n, (plainToLadder O D n).comp d = C.data₃ O D.K ∧ (forgetFrame O D n).comp d = d := by
  have ⟨h₀, h₁, h₂⟩ := C.data₃_comp (O := O) (D := D)
  have this (a) : ∃ r, plainToLadder O D n r = C.data₃ O D.K (Ser.X O a) ∧ forgetFrame O D n r = r := by
    rcases a with a | a | a
    · refine ⟨plainDataHom O D n (Ser.X O a), ?_, forgetFrame_data _⟩
      rw [plainToLadder_dataP, ← h₀, AlgHom.comp_apply, Cut.in₀, Ser.ev_X fun _ => Ser.X_mem _]
    · refine ⟨subSolutionHom O D n C.c _ (plainDataHom O D _ (Ser.X O a)), ?_, by rw [forgetFrame_sub (Summands₂.cut_le C), forgetFrame_data]⟩
      rw [plainToLadder_sub (Summands₂.cut_le C), plainToLadder_dataP, ← AlgHom.comp_apply, ← h₁, AlgHom.comp_apply, Cut.in₁, Ser.ev_X fun _ => Ser.X_mem _]
    · refine ⟨subSolutionHom O D n C.c' _ (noW O D _ (plainDataHom O D _ (Ser.X O a))), ?_, by rw [forgetFrame_sub (Summands₂.cut_le' C), forgetFrame_noW, forgetFrame_data]⟩
      rw [plainToLadder_other, plainToLadder_dataP, ← AlgHom.comp_apply, ← h₂, AlgHom.comp_apply, Cut.in₂, Ser.ev_X fun _ => Ser.X_mem _]
  choose r e u using this
  have m (a) : r a ∈ maximalIdeal _ := fun h => Ser.X_mem (O := O) a (.of_map (C.data₃ O D.K) _ (e a ▸ h.map (plainToLadder O D n)))
  exact ⟨Ser.ev O r, Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, Ser.ev_X m, e], Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, Ser.ev_X m, u]⟩

end ArtinAllFields.EF.Rat.CompressionFaces
