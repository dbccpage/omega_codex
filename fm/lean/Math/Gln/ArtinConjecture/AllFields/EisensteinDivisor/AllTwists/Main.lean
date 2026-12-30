import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists.Universal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RankOne
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Main
noncomputable section
namespace ArtinAllFields.AllTwists
open ArtinSoluble Iwasawa IsLocalRing EisensteinLadder Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T U V : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} [IsLocalRing R] [IsArtinianRing R]

theorem primitive_zeta (hS : S.Large) (le : S ≤ T) (hi : S.InfOrder S T) : IsPrimitive T.zeta := by
  have e : (maximalIdeal ℤ_[p]).map (algebraMap _ T.Λ) = Ideal.span {(p : T.Λ)} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  refine .of_map_ne_zero (Ideal.Quotient.mk (BaseChange₃.ZetaIdealMembership.gen p T.LevelClassGroup))
    (fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (e.le (Ideal.mem_map_of_mem _ m)))) fun h => BaseChange₃.zeta_notMem hS le hi ?_
  rw [BaseChange₃.fib, e]; exact Ideal.Quotient.eq_zero_iff_mem.1 h

theorem exists_raise {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (P : Th.ComplexesTheorems) (hS : S.Large) (hU : U.Large) (le : S ≤ U)
    {y : Pt O (S.Tor (n + 1) × Δ) R} (on : Th.IsPointOfSheet y.fst) (hs : U.IsSeedPt (BaseChange₃.upSeed le y.fst.centre)) :
    ∃ z : Pt O (U.Tor (n + 1) × Δ) R, Th.IsPointOfSheet z.fst ∧ U.Unr S z.fst ∧ z.fst.centre = BaseChange₃.upSeed le y.fst.centre ∧
      y.fst = z.fst.pull (S.toTor U _ le_rfl) ∧ y = z.pull ((S.toTor U _ le_rfl).prodMap (.id _)) := by
  obtain ⟨x, a, b, c, d, -⟩ := BaseChange₃.exists_raise P hS hU le on hs
  have := on.near.pComplete
  obtain ⟨z, rfl, e⟩ := exists_pair (maximalIdeal R) (PComplete.mem_maximalIdeal p R) (torMap _ (S.sec.comp ((lower le).comp U.art))) c fun t => by
    rw [Pt.coe_chr, ← map_one x, ← map_sub]
    refine d.ge ?_
    rw [Ideal.mem_comap, map_sub, map_one, push_of, map_div, div_eq_one.2, map_one, sub_self]
    · exact zero_mem _
    exact funext fun i => congrArg S.sec ((S.map_art_mapH_eq_art le _).trans ((P.hypU hS).artin_section _)).symm
  exact ⟨z, a, b, d, c.symm, e.symm⟩

theorem jacobson_le {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (φ : Γ →ₜ* Δ) :
    Ring.jacobson (Iwasawa O Γ) ≤ (Ring.jacobson (Iwasawa O Δ)).comap (push O φ).toRingHom := by
  rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal]
  exact fun a m u => m (IsUnit.of_map (push O φ) a u)

theorem associated_of_isXi (hC : Th.Carries S n) (hΞ : IsSelmer Th Ξ) (h : Th.GeneratesXiIdeal θ T) (le : S.DeepLE T) {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R}
    (on : Th.IsPointOfSheet y.fst) (hc : y.fst.centre = 𝔰) (ht : tors O _ ≤ RingHom.ker y.snd) : Associated (θ.val T y) (Ξ.val T y) := by
  subst hc
  have : CA.IsCNL R := {}
  have ch := hΞ.seed.chain
  choose a a0 a1 using on.near.seed.exists_isT hΞ.seed.large
  obtain ⟨P, ab, -, -, fl⟩ := hC _ on ch (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (ch _ _ rfl)⟩
  obtain ⟨k, nil⟩ := exists_nil on.near.seed
  let _ := y.toAlgebra
  let _ := y.fst.toAlgebra
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := {}
  replace fl : Gal.IsFlagged S (S.𝔸 O (n + 1)) P := fl (.id R) k nil
  replace fl : Gal.IsFlagged S (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) P := fl.map _ (jacobson_le (O := O) (.inl (S.Tor (n + 1)) T.LevelClassGroup)) (.id R) fun _ => rfl
  have co : y.ContOver (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := ⟨.id _, inferInstance, fun μ => by simp [RingHom.algebraMap_toAlgebra]⟩
  let ρ : MatRep F.G (Fin (n + 1)) R := MatRep.twist ⟨⟨P.mat, by rw [Gal.GPt.mat, fl.one]; exact Gal.toMat_one ..⟩, fun g h => by
    simp only [Gal.GPt.mat, fl.mul]; exact Gal.toMat_orderMul ..⟩ (y.snd.chr.comp T.toCl.toMonoidHom)
  exact AdicCompletionLimits.associated_iff.2 ((h _ y P on le_rfl ch co ht fl ab ρ fun _ => rfl).trans (hΞ.spec T le _ y P on le_rfl co fl ab ρ fun _ => rfl).symm)

variable (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hF : F.F1) (hd : S.IsDeep) (hS : S.Large)
  (hC : ∀ {S : F.Lev}, S.IsDeep → S.Large → Th.Carries S n) (hT : S.DeepLE T)
include P P₂ hF hd hS hC hT

theorem isXi_of_larger (hθ : Th.IsKatz θ) (hU : U.Large) (su : S ≤ U) (uv : U ≤ V) (tv : T.DeepLE V) (i1 : S.InfOrder S U) (i2 : U.InfOrder U V)
    (i3 : S.InfOrder T V) (K : Th.KatzXi U n V)
    (H : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (z : Pt O (U.Tor (n + 1) × V.LevelClassGroup) R) (y : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R),
      Th.IsPointOfSheet z.fst → U.Unr S z.fst → U.IsRegularPt z.fst.centre → tors O _ ≤ RingHom.ker z.snd → Th.IsPointOfSheet y.fst → S.IsRegularPt y.fst.centre →
      y.fst.centre ≤ 𝔰 → y.fst = z.fst.pull (S.toTor U _ le_rfl) → y = z.pull ((S.toTor U _ le_rfl).prodMap (.id _)) →
      ∃ θ' : U.BoundedMeasures z.fst.centre, Th.IsKatz θ' ∧ Associated (θ'.val V z) (θ.val V y)) : Th.GeneratesXiIdeal θ T := by
  intro A _ _ R _ _ _ _ y Q on hc ch co ht fl ab ρ hρ
  have cp : IsChainPt 𝔰 := ⟨hF, hd, hS, hθ.seed, fun i j e => Sd.mem_ratios.2 (hc (Sd.mem_ratios.1 (ch i j e)))⟩
  obtain ⟨Ξ, hΞ⟩ := exists_selmer P (hC hd hS) cp
  obtain ⟨𝔤, le, gen⟩ := BaseChange₃.exists_general hθ.seed
  have dV := hd.of_deepLE (hT.trans tv)
  have dU : U.IsDeep := fun w m => dV w (uv m)
  have top ⦃R : Type⦄ [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R) (on : Th.IsPointOfSheet y.fst)
      (hc : y.fst.centre ≤ 𝔤) (ht : tors O _ ≤ RingHom.ker y.snd) : Associated (θ.val V y) (Ξ.val V y) := by
    obtain rfl := gen.eq_of_le on.near.seed hc
    have sp : ∀ 𝔭 ∈ BaseChange₃.quots S y.fst.centre, BaseChange₃.Spares S U 𝔭 := fun _ m w a b => BaseChange₃.general_spares (P.hypU hS) gen (i1 w a b) m
    have r := BaseChange₃.general_regular hS gen
    obtain ⟨z, on', u, c, e1, e2⟩ := exists_raise P hS hU su on
      (BaseChange₃.isSeedPt_up (P.hypU hS) (P.hypU hU) su gen.1 fun i j l => sp _ (BaseChange₃.ratios_mem_quots l.ne)).1
    have ht' : tors O _ ≤ RingHom.ker z.snd := by simpa [tors, Pt.augIdeal_le_ker, e2] using ht
    obtain ⟨θ', hθ', a⟩ := H z y on' u (c ▸ BaseChange₃.isRegularPt_up (P.hypU hS) (P.hypU hU) su gen.1.eis_le r sp) ht' on r le e1 e2
    obtain ⟨Ξ', hΞ'⟩ := exists_selmer P (hC dU hU) (𝔰 := z.fst.centre) ⟨hF, dU, hU, on'.near.seed, fun i j e => by
      obtain ⟨f, hf, -⟩ := BaseChange₃.exists_euler su
      obtain ⟨k, l, lk, -⟩ := gen.1.seed j (by omega)
      obtain ⟨_, -, -, un⟩ := hθ.seed.seed j (by omega)
      obtain rfl : k = i := (un k l (Sd.mem_ratios.2 (le (Sd.mem_ratios.1 lk.zeta_mem)))).trans (un i (by omega) (cp.chain i j e)).symm
      rw [c, (BaseChange₃.ratios_upSeed (P.hypU hS) (P.hypU hU) su).1]
      exact Ideal.mem_comap.2 (hf ▸ Ideal.mul_mem_left _ _ lk.zeta_mem)⟩
    exact a.symm.trans ((associated_of_isXi (hC dU hU) hΞ' (K hθ') (dV.deepLE uv) on' rfl ht').trans
      (hΞ.unique P (hC hd hS) hΞ' P₂.levels (hC dU hU) su (dV.deepLE uv) z on' le_rfl u y e2 on le))
  have down {θ Ξ : S.BoundedMeasures 𝔰} (r : Reduces θ) (a : HasEuler Th θ) (b : HasEuler Th Ξ) (h : DvdOn V Th 𝔤 θ Ξ) : DvdOn T Th 𝔰 θ Ξ := by
    refine T.induction_add (P := fun W => DvdOn W Th 𝔰 θ Ξ → DvdOn T Th 𝔰 θ Ξ) tv.le id (fun W tw wv w m hw ih h => ih ?_)
      (h.spread P hS cp.seed le_rfl (hT.trans tv) r (primitive_zeta hU uv i2) gen.1 le)
    obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
    have sw := hT.le.trans tw
    exact h.cancel P hS cp.seed le_rfl (IsDeep.deepLE (fun w m => dV w (wv m)) sw) a b hw (tv.deep w m (mt (tw ·) hw)) (φ := ⟨φ, hφ.1⟩) hφ
      ((Inf.mono (i3 w m (mt (tw ·) hw)) sw).frob hw hφ)
  have a : HasEuler Th θ := fun T h w a b φ c _ _ _ _ y d e => .of_eq (hθ.euler T h w a b φ c y d e)
  have b : HasEuler Th Ξ := fun T h w a b φ c _ _ _ _ y d e => hΞ.euler P (hC hd hS) h a b c y d e
  rw [← hΞ.spec T hT A y Q on hc co fl ab ρ hρ]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.2 (down hΞ.reduces b a (fun _ _ _ _ y a b c => (top y a b c).symm.dvd) y on hc ht))
    (Ideal.span_singleton_le_span_singleton.2 (down hθ.reduces a b (fun _ _ _ _ y a b c => (top y a b c).dvd) y on hc ht))

theorem katzXi_of_self (K : ∀ {S : F.Lev}, S.IsDeep → S.Large → Th.KatzXi S n S) (hi : S.InfOrder S T) : Th.KatzXi S n T := by
  obtain _ | n := n
  · exact katzXi_zero P hS hT
  intro 𝔰 θ hθ
  obtain ⟨U, le, new, hU⟩ := BaseChange₃.exists_level_large T hS.witness hS.witnessBar _ (fresh_inf hS.toFull hθ.seed)
  have tu : T.DeepLE U := ⟨le, fun w a b => (new w a b).1⟩
  have dU := hd.of_deepLE (hT.trans tu)
  refine isXi_of_larger P P₂ hF hd hS hC hT hθ hU (hT.le.trans le) le_rfl tu (fun w a b => (em (w ∈ T)).elim (hi w · b) fun b => (new w a b).2)
    (fun _ a b => (b a).elim) (fun w a b => (new w a b).2) (K dU hU) fun z y on' u _ ht on _ hc _ e => ?_
  obtain ⟨θ', h⟩ := (P.atLevel hU _).exists_katz _ on'.near.seed
  exact ⟨θ', h, P₂.katzUnique hS hU (hT.le.trans le) le_rfl dU (fun _ a b => (b a).elim) hθ h z on' le_rfl u ht y e on hc⟩

end ArtinAllFields.AllTwists
