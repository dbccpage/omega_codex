import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Period.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.TaylorExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LocalConditions
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Characters.MainConjecture
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter
open scoped Det
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation (far ed₀ root evH pts Pts PowerSeriesMaxIdealExtension BB)
open ArtinSoluble.L.CharacterCase (IsList Places)
open ArtinSoluble.L.Fam.FamilyRankOne (places)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  {Λ R A A' : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing R] [IsCNL R] [PComplete p R] [CommRing A] [CommRing A']

scoped instance isIso : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
scoped instance isCNL_WW {𝒞 : Fam.Coef p} : IsCNL 𝒞.WW := {}

theorem ground (𝔫 : Sh.Num F) : CharacterCase.Ground B F.K := ⟨‹_›, fun g e => 𝔫.eq.ge (show toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup from e ▸ one_mem _), F.mu⟩
variable (𝔨) in
theorem isStd : CharacterCase.IsStd B 𝔨.𝔈.toRoots := fun n => by rw [← 𝔨.j_eq, ← 𝔨.Q.ζ_eq]

theorem tame (le : 𝔬.X ≤ S) : (tames S).Nonempty := by
  obtain ⟨P, e⟩ := QPlace.exists_char_eq 𝔨.prime.2
  have c : (Place.ofQ p P).char = .const 𝔨.l := by rw [← e]; exact Place.char_ofSeq _
  exact ⟨.ofQ p P, le ((𝔬.mem_X _).2 ⟨_, by simp, c⟩), fun m => by simpa [Germ.const_inj.1 (c.symm.trans m)] using 𝔨.ne⟩

variable (Λ S) in
def rho : MatRep F.G Unit (Iwasawa Λ S.LevelClassGroup) := .ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp (1 : F.G →* ℤˣ) * C.universalChar Λ F.G S.set)
theorem rho_apply (g i j) : rho S Λ g i j = Iwasawa.of Λ (S.toCl g) := by simp [rho, C.universalChar]
theorem isRep_rho : (rho S Λ).IsRep (Iwasawa Λ S.LevelClassGroup) S.set :=
  have := Fact.mk S.isLevel
  Fam.RankOneConditions.isRep (K := F.K) Λ (s := 1) continuous_const fun _ _ _ _ => rfl

def ch (T : ∀ v : B.PrimesAboveP F.K, Half v → Finset v.K.fixingSubgroup) (x : ∀ v : B.PrimesAboveP F.K, Half v → v.K.fixingSubgroup → A) : Conds B F Unit A :=
  fun v i => ∑ g ∈ T v i.1, .single (g, ()) (x v i.1 g)
theorem character_map_ringHom (a : A →+* A') (T x) : (ch (B := B) (F := F) T x).map a = ch T fun v i g => a (x v i g) :=
  funext₂ fun v i => (map_sum (Finsupp.mapRange.addMonoidHom a.toAddMonoidHom) ..).trans (by simp [ch])

theorem app_comp {I X Y : Type} [Fintype I] [DecidableEq I] (Δ : (I → Y) → A) (e : X → Y) (c : I → X →₀ A) :
    C.Gal.app (fun g => Δ fun i => e (g i)) c = C.Gal.app Δ fun i => (c i).mapDomain e := by
  obtain ⟨f, a, b⟩ := C.Gal.exists_multilinear Δ
  simp only [a, ← b]
  rw [C.Gal.app_multilinear f fun x => .single (e x) 1]
  simp [Finsupp.linearCombination_apply, Finsupp.mapDomain]

variable {s : ∀ v : B.PrimesAboveP F.K, Bool → Half v → PadicAbsoluteGaloisGroup₂ p} (hs : ∀ v : B.PrimesAboveP F.K, IsList v.K (s v))

theorem exists_form [Algebra ℤ_[p] R] (ne : (tames S).Nonempty) (w : Λ →+* R) [IsLocalHom w] : ∃ Δ, (places hs).IsStrictGaloisForm (W := R) (T := S.set) 1 Δ ∧
    ∀ (f : Iwasawa R S.LevelClassGroup →+* A) T x, C.Gal.app (f ∘ Δ) ((places hs).glue fun v i => ∑ g ∈ (T : ∀ v : B.PrimesAboveP F.K, Half v → _) v i, .single g
      ((x : ∀ v : B.PrimesAboveP F.K, Half v → v.K.fixingSubgroup → A) v i g)) = xi (f.comp (Iwasawa.mapCoeff _ w)) (rho S Λ) S (ch T x) := by
  unfold xi
  have := Fact.mk S.isLevel
  have h := Classical.epsilon_spec (MC.exists_isGal (B := B) (isRep_rho (Λ := Λ)) ne)
  generalize Classical.epsilon (IsGal (B := B) (rho S Λ) S) = Δ at h
  obtain ⟨z, hz, n, D, u, P, e⟩ := h
  let ε : Idx B F Unit ≃ (places hs).EmbeddingIndex := .sigmaCongrRight fun _ => .prodPUnit _
  have h : C.Gal.IsGal (K := F.K) (Iwasawa Λ S.LevelClassGroup) (rho S Λ) S.set (tames S) z fun g => Δ fun i => (Lines.inK _ (g i), ()) := ⟨_, _, _, D, u, P, fun _ => e _⟩
  replace h := CharacterCase.WedgeDagger.reindex (CharacterCase.HalfMap.isGal_map S.isLevel (ω := 1) (fun _ _ _ _ => rfl) (s := 1) (by simp) h w) ε
  rw [← Fam.FamilyRankOne.univ_eq (K := F.K) (S := S.set) (ω := 1) (e := 1) R (by simp)] at h
  refine ⟨_, ⟨z, hz, h⟩, fun f T x => ?_⟩
  refine ((CharacterCase.WedgeDagger.app_reindex _ ε _).trans (app_comp (f.comp (Iwasawa.mapCoeff _ w) ∘ Δ) (fun g => (Lines.inK F.G g, ())) _)).trans (congrArg _ (funext fun i => ?_))
  refine Finsupp.mapDomain_comp.symm.trans ((map_sum (Finsupp.mapDomain.addMonoidHom _) ..).trans (.trans ?_ (map_sum (Finsupp.mapDomain.addMonoidHom _) ..).symm))
  refine Finset.sum_congr rfl fun g _ => Finsupp.mapDomain_single.trans (.trans ?_ Finsupp.mapDomain_single.symm)
  exact congrArg (fun a => Finsupp.single (a, ()) _) (Lines.inK_coe _ (B.loc F.K i.1.emb g))

variable {𝒞 : Fam.Coef p} [Algebra ℤ_[p] 𝒞.WW] [C.Mix.Coef p 𝒞.WW] (W : Type) [CommRing W] [IsCNL W] [Ints p W]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
variable (k) in
theorem at_point (md : Mod 𝔬.X S) {P : Places B F.K} {z u} (H : P.Holds 𝒞.WW S.set z 𝔨.s u 1) {d} {Δ : P.Form 𝒞.WW S.set} (hd : P.IsDets (W := 𝒞.WW) (T := S.set) d) (hΔ : P.IsStrictGaloisForm 1 Δ)
    (mem : ∀ i, P.emb 𝔨.s i ∈ CharacterCase.half B 𝔨.s) :
    ∃ e : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ, ∀ (x : OneSidedWeightCharacter k 𝔨 S W) n ζ η, x.IsAt n ζ η →
      (∀ (v : B.PrimesAboveP F.K) (σ : Emb p v.K), wt (B.comp v.emb (η.comp S.toCl)) σ = if L.side σ = 𝔨.s then (k : ℂ_[p]) else 0) ∧
      ∃ (f : P.V → PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p) (h : ∀ v, Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]), (∀ v g, (η (S.toCl (P.loc v g)) : ℂ_[p]) = f v g.1) ∧
        (∀ v i, C.Rec.IsExp (P.F v) z (f v) (P.s v 𝔨.s i) k (h v i)) ∧ ∀ (x : ∀ v, Fin (P.a v) → Ultra ℂ_[p]) (c : P.Cond (Ultra ℂ_[p])),
        (∀ v, C.Gal.IsDagger (fun g => algebraMap ℂ_[p] _ (η (S.toCl (P.loc v g)))) (𝒞.isPoint_ultralimitRing.evHom η ∘ d v)
          (fun i g => algebraMap _ _ (h v i g.1)) fun i => x v i • c v i) → ∀ y, IsPartialLValueAtZero B η y → algebraMap _ (Ultra ℂ_[p]) (gam k 𝔬 * y) =
            𝒞.isPoint_ultralimitRing.evHom η e * ((∏ v, ∏ i, ((k : ℤ) - 1).toNat.factorial * x v i) * C.Gal.app (𝒞.isPoint_ultralimitRing.evHom η ∘ Δ) (P.glue c)) := by
  obtain ⟨_, ⟨e, rfl⟩, val⟩ := H d Δ hd hΔ
  refine ⟨e, fun x n ζ η at' => ?_⟩
  obtain ⟨χ, S', ψ', eχ, pt, cr, alg, wt, lim⟩ := exists_typ_val_eq_gam_mul 𝔬 W md x n ζ η at'
  obtain ⟨_, ex⟩ := hd.exists_isCharacterMultivector z (ground 𝔫) S.isLevel ⟨pt, cr, _, _, alg⟩
  choose h exp _ using ex
  have k1 i : (k • (CharacterCase.half B 𝔨.s).indicator (1 : GQ → ℤ)) (P.emb 𝔨.s i) = k := by simp [mem]
  have up g : (C.Mix.up χ g : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (η (S.toCl g)) := by rw [eχ]; rfl
  have ee : ⇑(C.Mix.ev S.set 𝒞.WW χ) = 𝒞.isPoint_ultralimitRing.evHom η := congrArg DFunLike.coe
    (pt.eq_ev S.isLevel ⟨𝒞.isPoint_ultralimitRing.evHom η, fun a => ev_algebraMap 𝒞.WW.subtype a η⟩ fun g => (ev_of 𝒞.WW.subtype _ η).trans (up g).symm).symm
  refine ⟨wt, fun v s => χ (Lines.inK _ (B.dec (P.g v) s)), h, fun v g => ?_, fun v i => k1 ⟨v, i⟩ ▸ exp v i, fun x c dg y hy => ?_⟩
  · dsimp only; rw [eχ, ← P.coe_loc, Lines.inK_coe]
  have l := val χ χ _ S' ψ' (fun v i => x v i • c v i) pt (by simp) cr alg (fun v => ⟨h v, exp v, by simpa only [up, ee] using dg v⟩)
    (by rw [map_one]; exact one_ne_zero)
  simp only [AddChar.map_nsmul_eq_pow, u.parallel, one_pow, Units.val_one, Int.cast_one, one_mul, map_one, div_one, Places.weightFactorialProduct, k1] at l
  rw [(Ultra.HasLim.const _).unique (l.congr (lim y hy)), ee, ← Fintype.prod_sigma', Finset.prod_mul_distrib, mul_assoc, mul_left_comm, ← CharacterCase.WedgeDagger.app_smul _ fun i : P.EmbeddingIndex => x i.1 i.2,
    ← C.Gal.app_mul (𝒞.isPoint_ultralimitRing.evHom η e), Nat.cast_prod]
  exact congrArg _ (congrArg₂ _ (funext fun _ => map_mul ..) (funext fun _ => Finsupp.mapDomain_smul ..))

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
