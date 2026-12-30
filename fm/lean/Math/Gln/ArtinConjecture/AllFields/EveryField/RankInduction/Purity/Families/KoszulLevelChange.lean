import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.StageLevelChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LineHeckePoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Sh (StageRingProduct sqMap TruncatedStageRing)
open HeckeTwists (kap)
open scoped Fr

theorem rel₀_anti (l : S ≤ T) : rel₀ (OO W) n T ≤ rel₀ _ n S := fun _ m => HeckeTwists.mem_rel₀ fun _ _ _ _ g _ k =>
  (rel₀_le_ker g).2 (((rel₀_le_ker g).1 k).imp_right fun h v o => h v fun m => o (T.mem_primes.2 (l (S.mem_primes.1 m)))) m

theorem exists_st [IsLocalRing R] [IsLocalRing B] [Algebra W R] [Algebra W B] (f : R →ₐ[W] B) (_ : IsLocalHom f) (j) :
    ∃ φ : TruncatedStageRing R j →ₐ[W] TruncatedStageRing B j, ∀ a, φ (algebraMap R _ a) = algebraMap B _ (f a) :=
  have l : maximalIdeal R ≤ (maximalIdeal B).comap f.toRingHom := fun _ m u => m (IsUnit.of_map f _ u)
  ⟨Ideal.quotientMapₐ _ f ((Ideal.pow_right_mono l _).trans (Ideal.le_comap_pow _ _)), fun _ => rfl⟩

theorem common_gen [IsLocalRing R] [IsLocalRing B] [IsNoetherianRing B] [Algebra W R] [Algebra W B] (σ : R →ₐ[W] B) (lo : IsLocalHom σ) [Nontrivial H] (x : StageRingProduct (TruncatedStageRing R) →+* H)
    {x' : StageRingProduct (TruncatedStageRing B) →+* H} (ae : Sh.FactorsThroughGerm x') (st : ∀ j, Sh.IsSt p (TruncatedStageRing B j)) (e : ∀ a : StageIndex₂ → R, x (fun i => algebraMap R _ (a i)) = x' fun i => algebraMap B _ (σ (a i))) :
    ∃ (C : ℕ → Type) (_ : ∀ j, CommRing (C j)) (_ : ∀ j, Algebra ℤ_[p] (C j)) (_ : ∀ j, Sh.IsSt p (C j)) (z : StageRingProduct C →+* H) (φ : ∀ i : StageIndex₂, TruncatedStageRing R i.1 →+* C i.1)
      (φ' : ∀ i : StageIndex₂, TruncatedStageRing B i.1 →+* C i.1), Sh.FactorsThroughGerm z ∧ x = z.comp (sqMap φ) ∧ x' = z.comp (sqMap φ') ∧ (∀ i, ∃ s : _ →ₐ[W] _, φ i = (φ' i).comp s.toRingHom) ∧
      ∀ a b, x (algebraMap R _ a) = x' (algebraMap B _ b) → ∀ i, φ i (algebraMap _ _ a) = φ' i (algebraMap _ _ b) := by
  choose s hs using exists_st σ lo
  obtain ⟨C, r, st, φ, z, ae, eq, ker⟩ := InductionComplexes.exists_quot B ae st
  refine ⟨C, r, fun j => (((φ j).comp (algebraMap W _)).comp (algebraMap ℤ_[p] W)).toAlgebra, st, z, fun i => (φ i.1).comp (s i.1).toRingHom, fun i => φ i.1, ae, RingHom.ext fun a => ?_, eq,
    fun i => ⟨s i.1, rfl⟩, fun a b h i => (congrArg (φ i.1) (hs _ a)).trans (ker (σ a) b ((e fun _ => a).symm.trans h) i.1)⟩
  obtain ⟨a, rfl⟩ : ∃ b : StageIndex₂ → R, (fun i => algebraMap R _ (b i)) = a := by choose b h using fun i => Ideal.Quotient.mk_surjective (a i); exact ⟨b, funext h⟩
  rw [e, eq]; simp only [← hs]; rfl

section
variable (𝔣 : Frame W n S) (𝔣' : Frame W n T) {𝔫 : Sh.Num D.K}

def Restr (X : 𝔣.Ops 𝔫) (X' : 𝔣'.Ops 𝔫) : Prop := ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, ∀ (B : Type) [CommRing B] (σ : TruncatedStageRing 𝔣.Λ i.1 →ₐ[W] TruncatedStageRing 𝔣'.Λ i.1) (φ : _ →+* B),
  (X' i).push φ (𝔫.lev S i.2) = (X i).push (φ.comp σ.toRingHom) (𝔫.lev S i.2)

theorem nonempty_down (j) : Nonempty (TruncatedStageRing 𝔣'.Λ j →ₐ[W] TruncatedStageRing 𝔣.Λ j) :=
  (exists_st (R := 𝔣'.Λ) (B := 𝔣.Λ) ⟨MvPowerSeries.C.comp MvPowerSeries.constantCoeff, by simp [MvPowerSeries.algebraMap_apply]⟩ ⟨by simp [MvPowerSeries.isUnit_iff_constantCoeff]⟩ j).nonempty

variable (l : S ≤ T)
include l

theorem restr_push {X : 𝔣'.Ops 𝔫} (c : 𝔣'.IsConst X) (ψ : ∀ i : StageIndex₂, TruncatedStageRing 𝔣'.Λ i.1 →ₐ[W] TruncatedStageRing 𝔣.Λ i.1) : Restr 𝔣 𝔣' (𝔫.push S (fun i => (ψ i).toRingHom) X) X :=
  Filter.Eventually.mono c fun i c B _ σ φ => by
    have := push_push (X i) (σ.comp (ψ i)).toRingHom φ subset_rfl (𝔫.lev_mono S l i.2)
    rw [(Sh.Oper.over_iff 𝔫.X (𝔫.isLev T i.2) _ (𝔫.isLev T i.2) subset_rfl (X i) (X i)).1 (c (σ.comp (ψ i)))] at this
    exact this.trans (push_push (X i) (ψ i).toRingHom (φ.comp σ.toRingHom) (𝔫.lev_mono S l i.2) subset_rfl).symm

theorem restr_hecke {v} (m : v ∉ T.primes) (k) : Restr 𝔣 𝔣' (𝔫.hecke _ S _ v k) (𝔫.hecke _ T _ v k) := (ae_snd (𝔫.mem_lev T v)).mono fun i h _ _ _ _ =>
  (Sh.Oper.push_hecke _ (𝔫.lev_mono S l i.2) (𝔫.isLev _ _) (𝔫.isLev _ _) _ (mt h.1 m) k).trans
    (Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev _ _) (𝔫.isLev _ _) _ (fun o => m (h.1 (𝔫.lev_mono S l _ o))) k).symm

theorem exists_up : ∃ σ : 𝔣.Λ →ₐ[W] 𝔣'.Λ, IsLocalHom σ ∧ ∀ a, 𝔣.ι (ultraLimitHom _ a) - 𝔣'.ι (ultraLimitHom _ (σ ∘ a)) ∈ rel₀ _ n S := by
  choose c e using fun k => exists_sub_mem_of_isNonHeckeCoordinate 𝔣' (c := 𝔣.var k) fun v i e => T.mem_primes.2 (l (S.mem_primes.1 (𝔣.mem k v i e)))
  replace e (k) := rel₀_anti l (e k)
  have le : rel₀ (OO W) n S ≤ maximalIdeal _ := le_maximalIdeal fun t => one_ne_zero (α := OO 𝔣.Λ) (𝔣.inj.le (t.ge trivial : 𝔣.ι 1 ∈ _))
  obtain ⟨φ, lo, x⟩ : ∃ φ : 𝔣.Λ →ₐ[W] 𝔣'.Λ, IsLocalHom φ ∧ ∀ k, φ (.X k) = c k := by
    obtain ⟨a, ha⟩ := Ser.exists_equiv (O := W) (σ := Fin 𝔣.r)
    obtain ⟨b, -⟩ := Ser.exists_equiv (O := W) (σ := Fin 𝔣'.r)
    obtain ⟨g, hg⟩ := AnalyticLocalRing.ex (O := W) (fun k => b.symm (c k)) fun k (u : IsUnit _) => (Submodule.sub_mem_iff_left _ (Ser.X_mem _)).1 (le (e k)) (.map _ (by simpa using u))
    exact ⟨b.toAlgHom.comp (g.comp a.symm.toAlgHom), ⟨fun a u => by simpa using u⟩, fun k => by simp [← ha, hg]⟩
  refine ⟨φ, lo, fun a => HeckeTwists.mem_rel₀ fun B _ _ _ g _ l => ?_⟩
  rw [map_sub, sub_eq_zero]
  refine HeckeTwists.seq_ext (g.toRingHom.comp (𝔣.ι.comp (ultraLimitHom _))) ((g.toRingHom.comp (𝔣'.ι.comp (ultraLimitHom _))).comp (φ.toRingHom.compLeft StageIndex₂)) (fun c => ?_) (fun k => ?_) (fun k => ?_) a
  · change g (𝔣'.ι (ultraLimitHom _ (φ ∘ MvPowerSeries.C ∘ c))) = g (𝔣.ι (ultraLimitHom _ _))
    rw [show φ ∘ MvPowerSeries.C ∘ c = MvPowerSeries.C ∘ c from funext fun i => φ.commutes (c i), 𝔣.scalar, 𝔣'.scalar]
  · change g (kap 𝔣 (.X k)) ∈ _
    rw [HeckeTwists.kap_X]; exact Rep.X_mem g _
  · change g (kap 𝔣 (.X k)) = g (kap 𝔣' (φ (.X k)))
    rw [x, HeckeTwists.kap_X, eq_comm, ← sub_eq_zero, ← map_sub]; exact l (e k)

theorem exists_common [Nontrivial R] (dp : T.IsDeep) {g : 𝕋 (OO W) D.K n →+* R} (k : rel₀ _ n S ≤ RingHom.ker g) :
    ∃ (C : ℕ → Type) (_ : ∀ j, CommRing (C j)) (_ : ∀ j, Algebra ℤ_[p] (C j)) (_ : ∀ j, Sh.IsSt p (C j)) (z : StageRingProduct C →+* R) (φ : ∀ i : StageIndex₂, TruncatedStageRing 𝔣.Λ i.1 →+* C i.1)
      (φ' : ∀ i : StageIndex₂, TruncatedStageRing 𝔣'.Λ i.1 →+* C i.1), Sh.FactorsThroughGerm z ∧ g.comp 𝔣.x = z.comp (sqMap φ) ∧ g.comp 𝔣'.x = z.comp (sqMap φ') ∧
      (∀ X X', Restr 𝔣 𝔣' X X' → ∀ᶠ i in Pat.StageUltrafilter₃, 𝔫.push S φ' X' i = 𝔫.push S φ X i) ∧
      ∀ a b, g (kap 𝔣 a) = g (kap 𝔣' b) → ∀ i, φ i (algebraMap _ _ a) = φ' i (algebraMap _ _ b) := by
  obtain ⟨σ, lo, e⟩ := exists_up 𝔣 𝔣' l
  replace e (a) := (RingHom.sub_mem_ker_iff g).1 (k (e a))
  have m {S : D.K.Lev} (𝔣 : Frame W n S) (a : StageIndex₂ → 𝔣.Λ) : 𝔣.x (fun i => algebraMap _ _ (a i)) = 𝔣.ι (ultraLimitHom _ a) := congrArg 𝔣.ι (Sh.lim_red 𝔣.Λ a)
  obtain ⟨C, i₁, i₂, i₃, z, φ, φ', ae, e₁, e₂, s, same⟩ := common_gen σ lo (g.comp 𝔣.x) (InductionComplexes.frame_ae 𝔣' g) (InductionComplexes.frame_datum_valid_of_isDeep 𝔣' dp).ring fun a => by
    rw [g.comp_apply, g.comp_apply, m, m]; exact e a
  refine ⟨C, i₁, i₂, i₃, z, φ, φ', ae, e₁, e₂, fun X X' h => Filter.Eventually.mono h fun i h => ?_, fun a b h => same a b ?_⟩
  · obtain ⟨s, e⟩ := s i
    rw [Sh.Num.push, Sh.Num.push, e]; exact h (C i.1) s (φ' i)
  · rw [g.comp_apply, g.comp_apply, InductionComplexes.x_const, InductionComplexes.x_const]; exact h
end

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild

variable (𝔱 : ComplexChoices W D) (hb : b + D.N ≤ n + 1) (t : Test)

variable (S) in
theorem tower_eq : t.tower n b S 𝔱 = twr 𝔱 hb (𝔱.fr n S).y.st (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w))
    (fun i u a => 𝔱.roots n b S i u (a - 1)) t := by
  cases t <;> rw [Test.tower, twr]; exacts [rfl, InductionComplexes.onBlock_eq 𝔱 hb _, InductionComplexes.onBlock_eq 𝔱 hb _]

theorem roots_eq {i : StageIndex₂} (φ : TruncatedStageRing (𝔱.fr n S).Λ i.1 →+* B) (u a) : φ (𝔱.roots n b S i u a) = 𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a =>
    (Units.map φ.toMonoidHom (((𝔱.fr n S).y.st.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1))) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ *
      Units.map (φ.comp (algebraMap ℤ_[p] _)).toMonoidHom (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a)) u a := by
  have k {A : Type} [CommRing A] (φ : A →+* B) (f : ℤ_[p] →+* A) (x : 𝔱.V.ι → Fin D.N → Aˣ) (m : 𝔱.V.ι → ℤ) (z : 𝔱.V.ι → Fin D.N → ℤ_[p]ˣ) :
      φ (𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a => (x u a ^ m u)⁻¹ * (z u a).map f.toMonoidHom) u a) =
      𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a => ((x u a).map φ.toMonoidHom ^ m u)⁻¹ * (z u a).map (φ.comp f).toMonoidHom) u a := by
    change φ (_ * _) = _ * _
    simp only [← map_zpow, Units.val_mul, map_mul, map_pow, map_natCast]; rfl
  rw [← k]; rfl

include hb

theorem tower_fin (dp : S.IsDeep) : ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) (t.tower n b S 𝔱) := by
  cases t <;> rw [Test.tower]; exacts [⟨0, .ord⟩, InductionComplexes.fin_comp 𝔱 dp hb, InductionComplexes.fin_crit 𝔱 dp hb]

theorem cones [Nontrivial R] (l : S ≤ T) (dS : S.IsDeep) (dT : T.IsDeep) {g : 𝕋 (OO W) D.K n →+* R} (k : rel₀ _ n S ≤ RingHom.ker g) (un : IsUnit (p : R))
    {L : Type*} (X : L → (𝔱.fr n S).Ops 𝔱.𝔫) (X' : L → (𝔱.fr n T).Ops 𝔱.𝔫) (res : ∀ l, Restr _ _ (X l) (X' l)) :
    Cones (Set.range .inr) (Sum.elim (fun l => (𝔱.fr n S).op (t.tower n b S 𝔱) g (X l)) fun k : New n S T =>
      (-1 : R) ^ (k.2.1 + 1) • (𝔱.fr n S).op (t.tower n b S 𝔱) g (𝔱.𝔫.hecke _ S _ k.1.1 (k.2 + 1)) - g ((-1) ^ (k.2.1 + 1) * (uT _ _ n).rev ⟨k.1.1, k.1.1.2⟩ (k.2 + 1)) • 𝟙 _)
      (Sum.elim (fun l => (𝔱.fr n T).op (t.tower n b T 𝔱) g (X' l)) 0) := by
  obtain ⟨C, _, _, _, z, φ, φ', ae, e, e', ps, same⟩ := exists_common (𝔫 := 𝔱.𝔫) (𝔱.fr n S) (𝔱.fr n T) l dT k
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dS
  have ok' := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n T) dT
  have δ (a v γ) := same _ _ (((RingHom.sub_mem_ker_iff g).1 (k (HeckeTwists.kap_δ _ v γ a))).trans ((RingHom.sub_mem_ker_iff g).1 (k (rel₀_anti l (HeckeTwists.kap_δ _ v γ a)))).symm)
  have sc (a : W) := same (.C a) (.C a) (congrArg g (((𝔱.fr n S).scalar fun _ => a).trans ((𝔱.fr n T).scalar fun _ => a).symm))
  have zp (i) : (φ i).comp (algebraMap ℤ_[p] _) = (φ' i).comp (algebraMap ℤ_[p] _) := RingHom.ext fun a => same (algebraMap _ _ a) (algebraMap _ _ a) (by rw [HeckeTwists.kap_sc, HeckeTwists.kap_sc]) i
  have bc := exists_common_baseChange_tower 𝔱 hb ok ok' φ φ' (tower_eq S 𝔱 hb t) (tower_eq T 𝔱 hb t) δ (fun i u a => sc (𝔱.j u a) i)
    (same _ _ (by rw [HeckeTwists.kap_X, HeckeTwists.kap_X, Frame.var_w, Frame.var_w])) fun i u a => by
      have this (a) (v : WildPrime D.K) : Units.map (φ i).toMonoidHom (((𝔱.fr n S).y.st.at_ i).δ a (S.loc v.1.place (frob v.1))) =
        Units.map (φ' i).toMonoidHom (((𝔱.fr n T).y.st.at_ i).δ a (T.loc v.1.place (frob v.1))) := Units.ext (δ a v ⟨frob v.1, (Sh.FixedFieldPlaces.isFrob_frob v.1).mem_D⟩ i)
      simp only [roots_eq, zp, this]
  have old (u : Sh.Tame S) (v : Sh.Tame T) (e : u.1.1 = v.1.1) : ((𝔱.fr n T).y.st.map (sqMap φ')).η v = ((𝔱.fr n S).y.st.map (sqMap φ)).η u ∧
      ((𝔱.fr n T).y.st.map (sqMap φ')).s v = ((𝔱.fr n S).y.st.map (sqMap φ)).s u :=
    ⟨funext₂ fun a i => (same ((𝔱.fr n S).y.η u a) ((𝔱.fr n T).y.η v a) (by rw [HeckeTwists.kap_η, HeckeTwists.kap_η]; simp only [e]) i).symm,
      funext₂ fun a i => (same ((𝔱.fr n S).y.s u a) ((𝔱.fr n T).y.s v a) (by rw [HeckeTwists.kap_s, HeckeTwists.kap_s]; simp only [e]) i).symm⟩
  have h := cones_gen ok ok' un ae e e' ⟨l, old, fun v m => funext₂ fun a i =>
      (same 0 ((𝔱.fr n T).y.η v a) (by rw [map_zero, map_zero, HeckeTwists.kap_η]; exact (RingHom.mem_ker.1 (k (η_mem m a))).symm) i).symm.trans (φ i).map_zero⟩
    (tower_fin 𝔱 hb t dS) (tower_fin 𝔱 hb t dT) bc X X' fun l => ps _ _ (res l)
  have s (v a) : g.comp (𝔱.fr n T).x ((𝔱.fr n T).y.st.s v a) = _ := congrArg g ((InductionComplexes.x_const _ _).trans ((𝔱.fr n T).s v a))
  simp only [s] at h
  delta Frame.op Frame.cx; delta InductionComplexes.ops id at h; exact h

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
