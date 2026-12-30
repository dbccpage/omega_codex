import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.GoingDown
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.ConeGenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.Lo
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO)

theorem ker_le {R L B k : Type} [CommRing R] [Field k] [Ring B] [Nontrivial B] [Algebra k B] {M : GeometricPointModule R L} {g : R →+* k} {ρ : L → B} (l : M.ker ≤ kerOf g ρ) :
    RingHom.ker M.g ≤ RingHom.ker g := fun r m => (map_eq_zero (algebraMap k B)).1 ((TowerConstituents.ev_C r).symm.trans (l (ModuleAnnihilators.alg_mem.2 m)))

theorem cancel {R R' T L K : Type} [CommRing R] [CommRing R'] [CommRing T] [Field K] (_ : CharZero K) {M : GeometricPointModule R L} {s : R →+* K} {θ θ' : L → K} {ρ : L → Module.End M.k M.V}
    (le : M.ker ≤ kerOf s θ) (i : R' →+* R) (j : T →+* R) (d) {m : L → ℕ} (ne : ∀ l, m l ≠ 0) (a : ∀ l, subst d (M.g.comp j) M.ρ l = m l • ρ l)
    (b : ∀ l, subst d (s.comp j) θ l = m l • θ' l) : kerOf (M.g.comp i) ρ ≤ kerOf (s.comp i) θ' := by
  have of := TowerConstituents.IsFractionSpecialization.of (f := ev M.g M.ρ) (f' := ev s θ)
  have C r := of (algebraMap R _ r)
  have X l := of (TowerConstituents.X R l)
  simp only [TowerConstituents.ev_C, TowerConstituents.ev_X] at C X
  refine TowerConstituents.IsFractionSpecialization.kerOf_le (fun r => C (i r)) (fun l => .of_nsmul (Nat.cast_ne_zero.2 (ne l)) ?_) le
  rw [← a, ← b]
  exact TowerConstituents.IsFractionSpecialization.subst (fun r => C (j r)) X d l

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔞 : LevelAlphabet 𝔱 S} {ℓ : Bool → OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → 𝔞.L} {𝔶 𝔰 𝔷 I J : Ideal (𝒰 (OO W) D.K n)} {M N : GeometricPointModule (𝒰 (OO W) D.K n) 𝔞.L} {C : Cut n}

theorem finite_of_occurs (dp : S.IsDeep) {o} (h : 𝔞.Occurs o b (down 𝔞 M)) : Module.Finite (𝒰 (OO W) D.K n) (_ ⧸ M.ker) :=
  have ⟨N, _, f, _, e⟩ := 𝔞.exists_ann dp o n b
  finite (data (OO W) D.K n).toRingHom M N f ((e _).1 h).2

theorem bad (dp : S.IsDeep) (h : 𝔞.Occurs false b (down 𝔞 M)) (m : Meets 𝔞 𝔶 M 𝔷) (q : 𝔷.IsPrime) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔷) : 𝔞.Bad 𝔶 b 𝔷 := by
  have key {K : Type} [Field K] (_ : CharZero K) (s : _ →+* K) (θ : _ → K) (l : (down 𝔞 M).ker ≤ kerOf s θ) : 𝔞.Con false b (kerOf s θ) := by
    obtain ⟨N, φ, g, ρ, si, -⟩ := TowerConstituents.exists_char s θ
    have e : N.ker = kerOf s θ := by rw [GeometricPointModule.ker, g, ρ, TowerConstituents.kerOf_char]
    exact ⟨N, LevelAlphabet.Con.occurs dp ⟨_, h, rfl⟩ si (l.trans e.ge), e⟩
  exact key (TowerConstituents.charZero_gen ch) _ _ (comp_le _ m)

section
variable (r : Ready 𝔱 A 𝔶 S) (ni : Nice (Cond.locus {} 𝔶 S) 𝔰 𝔶)
include r ni

theorem meets_mono (w : Purity₃.Btw (Cond.locus {} 𝔶 S) 𝔷 𝔰) (m : Meets 𝔞 𝔶 M 𝔷) : Meets 𝔞 𝔶 M 𝔰 := by
  have key {K K' : Type} [Field K] [Field K'] {s : _ →+* K} {s' : _ →+* K'} (e : RingHom.ker s = 𝔷) (e' : RingHom.ker s' = 𝔰) :
      kerOf s (𝔞.val 𝔶 s) ≤ kerOf s' (𝔞.val 𝔶 s') := by
    subst e e'
    exact TowerConstituents.IsFractionSpecialization.kerOf_le (f := s) (f' := s') (fun _ => .of _) (TowerConstituents.val_specialization_of_ker_le r ni (.id _) w.ge w.le le_rfl) w.le
  have := w.prime
  have := ni.prime
  exact le_trans m (key (TowerConstituents.ker_gen 𝔷) (TowerConstituents.ker_gen 𝔰))

theorem rigid_mono (h : Rigid 𝔞 ℓ 𝔶 M) (l : M.ker ≤ N.ker) (ge : Cond.locus {} 𝔶 S ≤ RingHom.ker M.g) (le : RingHom.ker N.g ≤ 𝔰) : Rigid 𝔞 ℓ 𝔶 N := by
  intro s U t ω e g
  have h := h s U t ω e g
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  rw [finsum_eq_sum_of_fintype] at h ⊢
  exact relation l _ _ _ _ _ (fun _ => TowerConstituents.val_specialization_of_ker_le r ni (.id _) ge (ker_le l) le _) h

theorem specialise (on : IsModuleOnLocus 𝔞 b M I) (h : Rigid 𝔞 ℓ 𝔶 M) (m : Meets 𝔞 𝔶 M 𝔰) (ge : Cond.locus {} 𝔶 S ≤ I) (reg : RegAt I 𝔰) (w : Purity₃.Btw I J 𝔰)
    (ch : (p : 𝒰 (OO W) D.K n) ∉ J) : ∃ N, IsModuleOnLocus 𝔞 b N J ∧ Rigid 𝔞 ℓ 𝔶 N ∧ Meets 𝔞 𝔶 N 𝔰 ∧ M.ker ≤ N.ker := by
  obtain ⟨rfl, oc⟩ := on
  have := w.prime
  have := ni.prime
  have := finite_of_occurs (TowerConstituents.deep r) oc
  obtain ⟨N, s, e, l, m⟩ := going_down M (g := gen 𝔰) (by rwa [TowerConstituents.ker_gen]) m w.ge (w.le.trans (TowerConstituents.ker_gen _).ge) (TowerConstituents.charZero_gen ch)
  exact ⟨N, ⟨e, LevelAlphabet.Con.occurs (TowerConstituents.deep r) ⟨_, oc, rfl⟩ s (comp_le _ l)⟩, rigid_mono r ni h l ge (e.le.trans w.le), m, l⟩
end

theorem meets_low {𝔶 𝔷 : Ideal (𝒰 (OO W) D.K C.k)} (r : Ready 𝔱 A 𝔶 S) (ni : Nice ((blk D b).locus 𝔶 S) 𝔷 𝔶) {d} (ca : 𝔞.Cancels C d b)
    {K : Type} [Field K] (ch : CharZero K) (s : 𝒰 (OO W) D.K n →+* K) (e : RingHom.ker (s.comp (C.constituentSubMap (OO W) D.K).toRingHom) = 𝔷) {ρ}
    (en : ends₃ (OO W) C S ≤ RingHom.ker (M.g.comp (C.data₃ (OO W) D.K).toRingHom))
    (oc : 𝔞.Occurs false b (M.on ((M.g.comp (C.data₃ (OO W) D.K).toRingHom).comp (C.in₁ _ _).toRingHom) ρ))
    (eρ : M.ρ = subst d (M.g.comp (C.data₃ (OO W) D.K).toRingHom) ρ)
    (m : M.ker ≤ kerOf s (subst d (s.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶 (s.comp (C.constituentSubMap (OO W) D.K).toRingHom)))) :
    Meets 𝔞 𝔶 (M.on (M.g.comp (C.constituentSubMap (OO W) D.K).toRingHom) ρ) 𝔷 := by
  obtain ⟨c, d', H⟩ := ca
  have n₀ := nice_sheet (Z := ∅) r.unob ni
  refine le_trans (cancel (θ' := 𝔞.val 𝔶 (s.comp (C.constituentSubMap (OO W) D.K).toRingHom)) ch m _ (C.data₃ (OO W) D.K).toRingHom d' (fun l => NeZero.ne (p ^ c l))
    (by rw [eρ]; exact H false (M.on _ ρ) en oc) fun l => ?_) ?_
  · obtain ⟨N, φ, g, ρ, si, -⟩ := TowerConstituents.exists_char (s.comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val 𝔶 (s.comp (C.constituentSubMap (OO W) D.K).toRingHom))
    have np : (p : 𝒰 (OO W) D.K C.k) ∉ 𝔷 := fun m => NeZero.natCast_ne p K ((map_natCast _ _).symm.trans (e.ge m))
    have eg : N.g.comp (C.in₁ _ _).toRingHom = φ.comp ((s.comp (C.constituentSubMap (OO W) D.K).toRingHom).comp (data (OO W) D.K C.k).toRingHom) := by
      rw [g]; exact RingHom.ext fun x => congrArg (fun x => φ (s x)) (AlgHom.congr_fun C.data₃_comp.2.1 x)
    have := H true N (by rw [g, RingHom.ker_comp_of_injective _ φ.injective]; exact fun _ h => ker_le m (en h))
      ((LevelAlphabet.con_P r ni np).occurs (TowerConstituents.deep r) si (by
        show _ ≤ kerOf (N.g.comp _) N.ρ
        rw [eg, ρ, TowerConstituents.kerOf_char, TowerConstituents.kerOf_eq r n₀ e])) l
    rw [g, ρ, funext (TowerConstituents.subst_char φ d), TowerConstituents.subst_char, ← map_nsmul, ← map_nsmul] at this
    exact φ.injective (RingHom.injective _ this)
  · generalize s.comp (C.constituentSubMap (OO W) D.K).toRingHom = s at e
    have key {K' : Type} [Field K'] {s' : _ →+* K'} (e' : RingHom.ker s' = 𝔷) : kerOf s (𝔞.val 𝔶 s) ≤ kerOf s' (𝔞.val 𝔶 s') :=
      TowerConstituents.IsFractionSpecialization.kerOf_le (f := s) (f' := s') (fun _ => .of _) (TowerConstituents.val_specialization_of_ker_le r n₀ (.id _) (n₀.ge.trans e.ge) (e.le.trans e'.ge) e'.le) (e.le.trans e'.ge)
    have := ni.prime
    exact key (TowerConstituents.ker_gen 𝔷)

variable (𝔱) in
theorem step (y : IsBase A 𝔶) (e : C.k' = 0) (b) : ∀ᶠ S in high A, ∀ (𝔞 : LevelAlphabet 𝔱 S) (ℓ 𝔰 𝔷 d), Ready 𝔱 A 𝔶 S → Ready 𝔱 A (summand 𝔶 C.c C.k) S →
    b + 2 * D.b ≤ C.k → 𝔞.IsStep 𝔶 C d b → Falls 𝔞 ℓ 𝔶 b C d → Inherits 𝔞 ℓ 𝔶 b C d → Foot (C.c + b) 𝔶 S 𝔰 → (p : 𝒰 (OO W) D.K n) ∉ 𝔰 →
    Purity₃.Btw ((zer D (C.c + b) (outside D (C.c + b))).all (OO W) n S) 𝔷 𝔰 → NoRigidModuleMeets 𝔞 ℓ (summand 𝔶 C.c C.k) b (summand 𝔷 C.c C.k) → NoRigidModuleMeets 𝔞 ℓ 𝔶 (C.c + b) 𝔷 := by
  filter_upwards [summand_cone y C b, end_unique y e (C.c + b)] with S sc un 𝔞 ℓ 𝔰 𝔷 d r r' f st fa inh ft ch w ih M on ri m
  have U := r.unob
  have := w.prime
  have cz : (p : 𝒰 (OO W) D.K n) ∉ 𝔷 := fun m => ch (w.le m)
  have ni := nice_foot (Z := {C.edge}) U ft ⟨w.prime, (all_mono fun j _ (h : j = _) => show _ ∨ _ by
    rw [h, Cut.edge, Cut.c]; cases C.first <;> simp only [cond] <;> omega : _ ≤ (zer D _ (outside D (C.c + b))).all _ n S).trans w.ge, w.le⟩
  have n₀ := nice_sheet U ni
  obtain ⟨N, on, ri, m, -⟩ := specialise r n₀ on ri m (nice_zer_locus_of_unob U _ ∅).ge (U.regAt (U.at_of_std std_blk) (nice_blk U ni))
    ⟨(nice_zer_locus_of_unob U _ _).prime, blk_le U, ni.ge⟩ fun m => cz (ni.ge m)
  obtain ⟨g, ρ, eg, en, oc, eρ⟩ := fa N 𝔰 on ri ft ch (meets_mono r { ft.toNice with ge := n₀.ge.trans w.le } ⟨w.prime, n₀.ge, w.le⟩ m)
  obtain rfl := un r.level r.large U N.k N.g g on.1 eg en
  have oc' : 𝔞.Occurs false b (down 𝔞 (N.on (N.g.comp (C.constituentSubMap (OO W) D.K).toRingHom) ρ)) := by
    have : (C.data₃ (OO W) D.K).toRingHom.comp (C.in₁ _ _).toRingHom = (C.constituentSubMap (OO W) D.K).toRingHom.comp (data _ _ _).toRingHom :=
      congrArg AlgHom.toRingHom C.data₃_comp.2.1
    rw [RingHom.comp_assoc, this] at oc
    exact oc
  refine ih _ ⟨by rw [← sc U, ← on.1]; rfl, oc'⟩ (inh (N.on N.g ρ) on.1 oc' ((congrArg (fun ρ => Rigid 𝔞 ℓ 𝔶 (N.on N.g ρ)) eρ).mp ri)) ?_
  have le : Cond.locus { zero := {C.edge} } 𝔶 S ≤ (zer D (C.c + b) {C.edge}).locus 𝔶 S :=
    locus_mono (ideal_mono (zer D _ _) (wt := fun _ _ => none) nofun fun _ _ => id) le_rfl U U ⟨fun _ _ _ _ _ _ => nofun, fun _ h => h.elim⟩ (U.at_of_std (std_zero_condition _))
  rw [Meets, st.prod 𝔷 { ni with ge := le.trans ni.ge }] at m
  exact meets_low r' (nice_blk r'.unob (nice_foot r'.unob (ft.summand (cut_le C).1) (btw_summand (cut_le C).1 f w))) st.cancel (TowerConstituents.charZero_gen cz) (gen 𝔷)
    (congrArg (summand · C.c C.k) (TowerConstituents.ker_gen 𝔷)) en oc eρ m

end ArtinAllFields.EF.Rat.LinkedModules.Lo
