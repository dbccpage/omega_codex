import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaCharacterProduct
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Ends
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

structure LevelAlphabet.Down (𝔞 : LevelAlphabet 𝔱 S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (C : Cut n) (d : 𝔞.L → 𝔞.L →₀ C.𝕋₃ (OO W) D.K) (b : ℕ) (𝔰 : Ideal (𝒰 (OO W) D.K n)) : Prop where
  eq : ∀ x, Btw ((zer D (C.c + b) {C.edge}).all _ n S) x 𝔰 → 𝔞.Q 𝔶 C d (sum C x) = 𝔞.P 𝔶 x
  mono : ∀ 𝔮 𝔵, Btw (sums _ C (C.c + b) S) 𝔮 𝔵 → Btw 𝔮 𝔵 (sum C 𝔰) → 𝔞.Q 𝔶 C d 𝔮 ≤ 𝔞.Q 𝔶 C d 𝔵
  low : ∀ o 𝔮 (M : GeometricPointModule (C.𝕋₃ (OO W) D.K) 𝔞.L), Btw (sums _ C (C.c + b) S) 𝔮 (sum C 𝔰) → (p : 𝒰 (OO W) D.K n) ∉ 𝔮 → ends₃ _ C S ≤ RingHom.ker M.g →
    𝔞.Occurs o b (M.on (M.g.comp (C.in₁ _ _).toRingHom) M.ρ) → kerOf (M.g.comp (C.in₀ _ _).toRingHom) (subst d M.g M.ρ) ≤ 𝔞.Q 𝔶 C d 𝔮 →
    kerOf (M.g.comp (C.in₁ _ _).toRingHom) M.ρ ≤ 𝔞.P (summand 𝔶 C.c C.k) (summand 𝔮 C.c C.k)
  lift : ∀ 𝔮 M, Btw (sums _ C (C.c + b) S) 𝔮 (sum C 𝔰) → (p : 𝒰 (OO W) D.K n) ∉ 𝔮 → (∀ j, (uS _ _ C.k).t j ∉ summand 𝔮 C.c C.k) →
    𝔞.Alone (summand 𝔶 C.c C.k) b (summand 𝔮 C.c C.k) → 𝔞.Occurs true (C.c + b) M → 𝔞.OnEnd C d true b M → M.ker ≤ 𝔞.Q 𝔶 C d 𝔮 →
    ∃ 𝔮', Btw (sums _ C (C.c + b) S) 𝔮' 𝔮 ∧ M.ker = 𝔞.Q 𝔶 C d 𝔮'

set_option maxHeartbeats 800000
namespace TowerConstituents
theorem in_mem {a} : C.in₀ (OO W) D.K a ∈ 𝔮.comap (C.data₃ _ _) ↔ a ∈ hecke 𝔮 := by
  rw [Ideal.mem_comap, Ideal.mem_comap, ← (C.data₃_comp (O := OO W) (D := D)).1]; rfl

theorem unit_ne (h : Clear b 𝔶 S 𝔰) {I} (w : Btw I 𝔮 (sum C 𝔰)) {u} (ne : u ∉ hecke 𝔰) : C.in₀ (OO W) D.K u ∉ 𝔮.comap (C.data₃ _ _) := fun m =>
  ne (in_mem.1 ((gen_sum (h.zero_condition_all_le _) (C.data₃ _ _) sumMap_sub_mem_tIdeal.2.2).2.le (w.le m)))

theorem low {𝔞 : LevelAlphabet 𝔱 S} {d o} {M : GeometricPointModule (C.𝕋₃ (OO W) D.K) 𝔞.L} (r : Ready 𝔱 A (summand 𝔶 C.c C.k) S) (can : 𝔞.Cancels C d b) (h : Clear (C.c + b) 𝔶 S 𝔰)
    (onto : ∃ u ∉ hecke 𝔰, ∀ r, ∃ a, C.in₀ (OO W) D.K u * r - C.in₀ (OO W) D.K a ∈ ends₃ (OO W) C S) (w : Btw (sums _ C (C.c + b) S) 𝔮 (sum C 𝔰))
    (N : Nice (Cond.locus {} (summand 𝔶 C.c C.k) S) (summand 𝔮 C.c C.k) (summand 𝔶 C.c C.k)) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮) (k : ends₃ _ C S ≤ RingHom.ker M.g)
    (oc : 𝔞.Occurs o b (M.on (M.g.comp (C.in₁ _ _).toRingHom) M.ρ)) (l : kerOf (M.g.comp (C.in₀ _ _).toRingHom) (subst d M.g M.ρ) ≤ 𝔞.Q 𝔶 C d 𝔮) :
    kerOf (M.g.comp (C.in₁ _ _).toRingHom) M.ρ ≤ 𝔞.P (summand 𝔶 C.c C.k) (summand 𝔮 C.c C.k) := by
  have := w.prime; have := charZero_gen ch
  obtain ⟨⟨u, ne, su⟩, c, d', can⟩ := And.intro onto can
  obtain ⟨M', φ, eg, eρ, k', oc'⟩ := exists_low 𝔞 r N (zero_condition_all_le_sums.trans w.ge) ch
  replace ne := unit_ne h w ne
  rw [← ker_comp] at ne
  rw [← kerOf_eq (s := (gen 𝔮).comp (C.constituentSubMap (OO W) D.K).toRingHom) r N (ker_comp 𝔮 (C.constituentSubMap _ _)), ← (comp_in C _).2.1]
  rw [LevelAlphabet.Q, LevelAlphabet.prodVal, ← (comp_in C _).1] at l
  generalize (gen 𝔮).comp (C.data₃ (OO W) D.K).toRingHom = s, 𝔞.val (summand 𝔶 C.c C.k) ((gen 𝔮).comp (C.constituentSubMap (OO W) D.K).toRingHom) = θ at l ne eg eρ ⊢
  have sc (z) : IsFractionSpecialization (ev (M.g.comp (C.in₀ _ _).toRingHom) (subst d M.g M.ρ)) (ev (s.comp (C.in₀ _ _).toRingHom) (subst d s θ)) (algebraMap M.k _ (M.g z)) (s z) := by
    obtain ⟨a, q⟩ := su z
    refine ⟨algebraMap _ _ a, algebraMap _ _ u, ?_⟩
    simp only [ev_C, ← RingHom.map_mul]
    rw [eg, RingHom.ker_comp_of_injective _ φ.injective] at k'
    exact ⟨ne, Algebra.commutes _, congrArg _ ((M.g.map_mul ..).symm.trans ((RingHom.sub_mem_ker_iff M.g).1 (k q))), (s.map_mul ..).symm.trans ((RingHom.sub_mem_ker_iff s).1 (k' q))⟩
  refine IsFractionSpecialization.kerOf_le (fun _ => sc _) (fun l => .of_nsmul (m := p ^ c l) (NeZero.ne _) ?_) l
  have e := can _ M' k' oc' l
  rw [eg, eρ, funext (subst_char φ d), subst_char, ← map_nsmul, ← map_nsmul] at e
  rw [← can o M k oc l, ← φ.injective (RingHom.injective _ e)]
  exact IsFractionSpecialization.subst sc (fun l => by convert IsFractionSpecialization.of (X (𝕋 (OO W) D.K n) l) <;> first | rw [ev_X] | infer_instance) d' l
end TowerConstituents

open TowerConstituents in
theorem down (𝔱 : ComplexChoices W D) (e : C.k' = 0) (y : IsBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ (𝔞 : LevelAlphabet 𝔱 S) d 𝔰, Ready 𝔱 A 𝔶 S → Ready 𝔱 A (summand 𝔶 C.c C.k) S →
    𝔞.IsStep 𝔶 C d b → Clear (C.c + b) 𝔶 S 𝔰 → 𝔞.Down 𝔶 C d b 𝔰 := by
  filter_upwards [ends_onto e y, sums_down e y b] with S onto dn 𝔞 d 𝔰 r r' st h
  have cl := (cut_le C).1
  have h' := h.summand cl
  have bt {𝔮} (w : Btw (sums _ C (C.c + b) S) 𝔮 (sum C 𝔰)) : Btw ((blk D b).locus (summand 𝔶 C.c C.k) S) (summand 𝔮 C.c C.k) (summand 𝔰 C.c C.k) :=
    have l : summand 𝔮 C.c C.k ≤ summand 𝔰 C.c C.k := (Ideal.comap_mono w.le).trans (gen_sum (h.zero_condition_all_le _) (C.constituentSubMap _ _) sumMap_sub_mem_tIdeal.1).2.le
    ⟨w.prime.comap _, h'.locus_le r'.unob std_blk.valid ⟨w.prime.comap _, blk_le_summand (zero_condition_all_le_sums.trans w.ge), l⟩, l⟩
  have N {𝔮} (w) := nice_sheet r' (h'.nice (@bt 𝔮 w))
  refine ⟨fun x w => ?_, fun 𝔮 𝔵 w w' => ?_, fun o 𝔮 M w ch k oc l => ?_, fun 𝔮 M w ch t al oc ⟨g, ρ, eg, k, oc', eρ⟩ l => ?_⟩ <;> have := w.prime
  · have N := @N (sum C x) ⟨inferInstance, sums_le_sum w.ge, Ideal.comap_mono w.le⟩
    have k := all_le_iff.1 w.ge
    refine ((prod_le (s := gen (sum C x)) (s' := (gen x).comp (sumMap (OO W) D C).toRingHom) (d := d) r' N (ker_gen _) (ker_comp x (sumMap _ D C)) N.ge le_rfl).antisymm 
      (prod_le (s' := gen (sum C x)) (s := (gen x).comp (sumMap (OO W) D C).toRingHom) r' N (ker_comp ..) (ker_gen _) N.ge le_rfl)).trans ?_
    rw [← (comp_in C _).1, (gen_sum w.ge _ sumMap_sub_mem_tIdeal.1).1, (gen_sum w.ge _ sumMap_sub_mem_tIdeal.2.2).1, (comp_in C _).1, LevelAlphabet.P, st.prod x (h.nice ⟨w.prime,
      h.locus_le r.unob (Cond.Std.valid (b := n + 1) ⟨std.wt, std.tie⟩) ⟨w.prime, all_le_iff.2 ⟨k.1, (all_le_iff.1 k.1).2.1, k.2.2⟩, w.le⟩, w.le⟩), LevelAlphabet.prodVal]
  · have := w'.prime
    exact prod_le (s := gen 𝔮) (s' := gen 𝔵) r' (N ⟨w'.prime, w.ge.trans w.le, w'.le⟩) (ker_gen _) (ker_gen _) (N ⟨w.prime, w.ge, w.le.trans w'.le⟩).ge w.le
  · exact low r' st.cancel h (onto _ _ h) w (N w) ch k oc l
  · have lo := low (M := M.on g ρ) r' st.cancel h (onto _ _ h) w (N w) ch k oc' (by dsimp only; rwa [eg, ← eρ])
    have inn := h'.inner (bt w) (by rwa [Ideal.mem_comap, map_natCast]) t
    have c : 𝔞.Con true b _ := ⟨_, oc', rfl⟩
    have g₀ (z) : g (C.in₀ _ _ z) = M.g z := RingHom.congr_fun eg z
    obtain ⟨u, ne, su⟩ := onto _ _ h
    have V := zero_condition_all_le_sums.trans w.ge
    obtain ⟨𝔮', w', e'⟩ := dn 𝔰 𝔮 _ (RingHom.ker g) h w ch (fun j q m => by
        obtain ⟨i, hi, ej⟩ : ∃ i < C.k, C.c + i = j := ⟨j - C.c, by
          have := j.2; have := C.4; revert q; unfold Cut.c Cut.edge; cases C.first <;> simp only [cond] <;> omega⟩
        exact t ⟨i, hi⟩ ((t_mem_summand cl _).2 (by simpa only [ej]))) rfl (FlaggedLoci.noeth (Ideal.comap_mono (sheet_le r' (at_blk r' b))) (noeth r'))
      ⟨RingHom.ker_isPrime g, sup_le (sup_le k (Ideal.map_le_iff_le_comap.2 (LevelAlphabet.centre_P.ge.trans ((Ideal.comap_mono (al.le r' inn c lo)).trans (centre_ker _).le))))
        (Ideal.map_le_iff_le_comap.2 fun z m => (g₀ z).trans (oc.ker m)), fun z m => by
          obtain ⟨a, q⟩ := su z
          have : a ∈ hecke 𝔮 := (ker_comp 𝔮 (data _ _ n)).le (centre_char.le (l ((centre_ker M).ge ((g₀ a).symm.trans
            ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ m)).1 (k q))))))
          exact ((w.prime.comap (C.data₃ _ _)).mem_or_mem ((Submodule.sub_mem_iff_left _ (in_mem.2 this)).1 (V (ends_le q)))).resolve_left (unit_ne h w ne)⟩
    have := w'.prime
    refine ⟨𝔮', w', ?_⟩
    rw [GeometricPointModule.ker, eρ, ← eg, LevelAlphabet.Q, ← (comp_in C _).1]
    refine IsFractionSpecialization.kerOf_eq (f := (algebraMap M.k (Module.End M.k M.V)).comp g) (f' := (gen 𝔮').comp (C.data₃ (OO W) D.K).toRingHom) (fun z => .of (C.in₀ _ _ z))
      (IsFractionSpecialization.subst .of (fun l => ?_) d) ?_ fun c ne => (IsUnit.mk0 (g c) ((map_ne_zero (algebraMap M.k (Module.End M.k M.V))).1 ne)).map (algebraMap M.k _)
    · obtain ⟨a, c, m, t, k⟩ := exists_frac r' { inn with toNice := N w } (al _ c lo) l
      have E := RingHom.congr_fun (comp_in C (gen 𝔮')).2.1
      have N := N ⟨w'.prime, w'.ge, w'.le.trans w.le⟩
      exact ⟨C.in₁ _ _ a, C.in₁ _ _ c, fun z => m (w'.le ((ker_gen 𝔮').le ((E c).symm.trans z))), Algebra.commutes (g _), k, (congrArg (· * _) (E c)).trans
        (((fine (s := (gen 𝔮').comp (C.constituentSubMap (OO W) D.K).toRingHom) N (N.ge.trans (ker_comp ..).ge) (ker_comp ..).le).spec r' t).trans (E a).symm)⟩
    · rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), ker_comp, e']

end ArtinAllFields.EF.RankInduction₂.Purity₃
