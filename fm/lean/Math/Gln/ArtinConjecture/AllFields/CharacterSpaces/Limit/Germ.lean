import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Part01
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] [IsLocalRing B] [IsLocalRing R] {D : Ends E O}

variable (T R) in
theorem exists_endHom [PComplete p R] (b : Bool) :
    ∃ ev : Iwasawa R T.LevelClassGroup →+* R, (∀ μ, T.endLValue b μ = ev μ) ∧ (∀ r, ev (algebraMap R _ r) = r) ∧ ∀ μ, residue R (ev μ) = residue R (aug R _ μ) := by
  cases b
  · exact ⟨(aug R _).toRingHom, fun μ => add_zero _, (aug R _).commutes, fun _ => rfl⟩
  have c := (isFn_dε (S := T)).continuous
  have i1 : T.int (1 : Iwasawa R T.LevelClassGroup) F.dε = 0 := by
    obtain ⟨f, e⟩ := isFn_dε (S := T)
    have z : F.dε 1 = 0 := by simpa using F.dε_mul 1 1
    rw [e, Function.comp_apply, map_one] at z
    rw [int, ← (of R).map_one, measureIntegral_of c, e, Function.comp_apply, Function.comp_apply, toCl_out, z, map_zero]
  have q0 : (F.q : ResidueField R) = 0 := by
    obtain ⟨m, hm, e⟩ := F.q_spec
    rw [e, Nat.cast_pow, ← map_natCast (residue R), (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R), zero_pow hm.ne']
  let l : Iwasawa R T.LevelClassGroup →ₗ[R] R := (aug R _).toLinearMap + (F.q : R) • ⟨⟨(T.int · F.dε), fun μ ν => moment_add_left μ ν c⟩, fun r μ => moment_smul_left μ c r⟩
  have hl (μ) : l μ = aug R _ μ + F.q * T.int μ F.dε := rfl
  let a := AlgHom.ofLinearMap l (by rw [hl, i1]; simp) fun μ ν => by simp only [hl, int_dε_mul, map_mul]; ring
  exact ⟨a.toRingHom, fun _ => rfl, a.commutes, fun μ => show residue R (l μ) = _ by rw [hl]; simp [q0]⟩

theorem exists_deform [PComplete p B] [IsArtinianRing R] (hT : T.HasSplitArtinAndInjectiveUnits) (x : Pt O (T.Tor (N + 1)) B) (q : Iwasawa B T.LevelClassGroup →+* R) [IsLocalHom q] (b : Bool) :
    ∃ (x' : Pt O (T.Tor (N + 1)) R) (ev : Iwasawa R T.LevelClassGroup →+* R), x'.centre = x.centre ∧
      x'.pull (T.trunc N) = (x.pull (T.trunc N)).map (q.comp (algebraMap B _)) ∧
      (T.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x → T.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x') ∧ (∀ μ, T.endLValue b μ = ev μ) ∧
      ∀ S : F.Lev, ((x'.germ T.LevelClassGroup).pull (S.divTw T N)).map ev = ((x.germ T.LevelClassGroup).pull (S.divTw T N)).map q := by
  set k := q.comp (algebraMap B _)
  have hp : (p : R) ∈ maximalIdeal R := map_natCast k p ▸ map_nonunit k _ (PComplete.mem_maximalIdeal p B)
  have : PComplete p R := .of_mem _ hp
  obtain ⟨ev, e1, e2, e3⟩ := exists_endHom T R b
  have q3 (μ) : residue R (q μ) = residue R (k (aug B _ μ)) := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, RingHom.comp_apply, ← map_sub]
    exact map_nonunit q _ fun h => by simpa using h.map (aug B T.LevelClassGroup)
  obtain ⟨η, hη⟩ : ∃ η : T.Tor (N + 1) →* Rˣ, ∀ t, (η t : R) = ev (of R (T.art (t (Fin.last N)))) * q (of B (T.art (t (Fin.last N)))⁻¹) :=
    ⟨(Pt.chr ev * (Pt.chr q).comp invMonoidHom).comp (T.art.toMonoidHom.comp (Pi.evalMonoidHom _ (Fin.last N))), fun _ => rfl⟩
  have m (t) : (η t : R) - 1 ∈ maximalIdeal R := by rw [← residue_eq_zero_iff, hη]; simp only [map_sub, map_mul, e3, q3, aug_of, map_one, mul_one, sub_self]
  have sm : Pt.Small p η := ⟨_, inferInstance, hp, m⟩
  have tl (t) : T.trunc N t (Fin.last N) = 1 := Fin.snoc_last (α := fun _ => T.H) ..
  have el (a) : T.emb (Fin.last N) a (Fin.last N) = a := Pi.mulSingle_eq_same (M := fun _ => T.H) ..
  refine ⟨(x.map k).twist η, ev, by rw [Pt.centre_twist, Pt.centre_map], ?_, fun z => IU_le_ker_iff.2 fun a ha => ?_, e1, fun S => ?_⟩
  · rw [Pt.twist_pull _ _ sm, show η.comp (T.trunc N).toMonoidHom = 1 from MonoidHom.ext fun t => Units.ext ((hη (T.trunc N t)).trans (by simp [tl])), Pt.twist_one]
    rfl
  · rw [Pt.chr_twist _ sm, MonoidHom.mul_apply, IU_le_ker_iff.1 (ker_up z k) a ha, one_mul, Units.ext_iff, hη, el, T.mem_U.1 ha]; simp
  have ga {R : Type} [CommRing R] (x : Pt O (T.Tor (N + 1)) R) (ν) : aug R _ (x.germ T.LevelClassGroup ν) = x (push O (.fst _ _) ν) := DFunLike.congr_fun x.germ_aug ν
  refine Pt.ext_of_sub_mem (maximalIdeal R) hp (fun μ => ?_) (MonoidHom.ext fun a => Units.ext ?_)
  · rw [← residue_eq_zero_iff, map_sub, Pt.map_apply, Pt.map_apply, e3, q3, Pt.pull_apply, Pt.pull_apply, ga, ga, ← map_sub, residue_eq_zero_iff]
    exact (x.map k).twist_sub_mem m _
  · have e : T.art ((S.divTw T N a).1 (Fin.last N)) = (S.divTw T N a).2⁻¹ := by
      show T.art (T.trunc N _ (Fin.last N) * (T.emb _ (T.sec a.2) (Fin.last N))⁻¹) = a.2⁻¹
      rw [tl, el, one_mul, map_inv, hT.artin_section]
    rw [Pt.coe_chr_map, Pt.coe_chr_map, Pt.chr_pull, Pt.chr_pull]
    generalize S.divTw T N a = c at e
    have i : ev (of R c.2⁻¹) * ev (of R c.2) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rw [Pt.coe_chr, Pt.coe_chr, Pt.germ_of, Pt.germ_of, map_mul, map_mul, e2, Pt.chr_twist _ sm, MonoidHom.mul_apply, Units.val_mul, hη, e, inv_inv,
      Pt.coe_chr_map, mul_assoc, mul_right_comm, i, one_mul]; rfl

theorem associated_L (P : D.PartI) (hS : S.Large) (hT : T.Large) (uS : S.HasSplitArtinAndInjectiveUnits) (uT : T.HasSplitArtinAndInjectiveUnits) (d : S.DeepLE T)
    {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : D.IsKatz θ) {𝔱 : Ideal (T.𝔸 O (n + 1))} {θ' : T.BoundedMeasures 𝔱} (hθ' : D.IsKatz θ')
    {x : Pt O (T.Tor (n + 1 + 1)) R} (hx : T.Near x) (z : T.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x)
    {ρ} (e : ρ = x.pull (T.trunc _)) {ρ₀} (e₀ : ρ₀ = ρ.pull (S.toTor T _ le_rfl)) (hρ : IsPointOfTheory D ρ) (un : T.Unr S ρ) (h₀ : IsPointOfTheory D ρ₀)
    (le : ρ₀.centre ≤ 𝔰) (le' : ρ.centre ≤ 𝔱) (reg : S = T ∨ T.IsRegularPt ρ.centre ∧ S.IsRegularPt ρ₀.centre ∧ (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      D.theory.hecke ρ₀ (F.prime w) = ∏ i, (1 - Polynomial.C (ρ.chr (T.emb i (T.loc w φ))).1 * Polynomial.X))) : Associated (θ.L x) (θ'.L x) := by
  have h := P.atLevel hS n
  have h' := P.atLevel hT n
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx
  rw [Pt.map_pull] at e
  subst e
  rw [Pt.map_pull] at e₀
  subst e₀
  have ov := over_of_near h₀.1 le
  rw [Pt.centre_map] at le le' reg
  rw [Pt.centre_map] at reg
  replace un := unr_down i un
  have o := isPointOfTheory_of_map h' hu.trunc i hρ
  have o₀ := isPointOfTheory_of_map h (near_lower uS uT d.le o.1 un h₀.1) i h₀
  have := hu.pComplete
  rw [θ.map_L_level (over_of_near o₀.1 le) ov, θ'.map_L hu hx le']
  refine Associated.map _ (associated_of_artinian_localHom fun C _ _ _ q _ => associated_iff.2 ?_)
  obtain ⟨x', ev, c, tr, iu, e1, e2⟩ := exists_deform uT u q (D.e₀ (n + 1))
  have key {S : F.Lev} (h : D.AtLevel S (n + 1)) (d : S.DeepLE T) {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : D.IsKatz θ)
      {ρ₀} (o₀ : IsPointOfTheory D ρ₀) (e₀ : ρ₀ = (u.pull (T.trunc _)).pull (S.toTor T _ le_rfl)) (un : T.Unr S (u.pull (T.trunc _))) (le : ρ₀.centre ≤ 𝔰)
      (reg : S = T ∨ T.IsRegularPt (u.pull (T.trunc _)).centre ∧ S.IsRegularPt ρ₀.centre ∧ (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      D.theory.hecke ρ₀ (F.prime w) = ∏ i, (1 - Polynomial.C ((u.pull (T.trunc _)).chr (T.emb i (T.loc w φ))).1 * Polynomial.X))) : D.T D.e₀ x' = Ideal.span {q (θ.L u)} := by
    have le' := (ρ₀.centre_map_le (q.comp (algebraMap B _))).trans le
    have ov := over_of_near (near_map o₀.1 _) le'
    subst e₀
    have ov' : S.Over 𝔰 (((u.germ T.LevelClassGroup).pull (S.divTw T _)).map q).fst := by rw [Pt.fst, Pt.map_pull, ← Pt.fst, BoundedMeasures.fst_germ_divTw]; exact ov
    rw [hθ.cut T d hT x' (nil_of_isArtinianRing (c ▸ hu.seed)) (iu (ker_down i z)) _ tr.symm _ (Pt.map_pull ..).symm (o.art h' _) (unr_up un _) (o₀.art h _) le'
      (reg.imp_right fun ⟨a, b, r⟩ => ⟨by rwa [Pt.centre_map], by rwa [Pt.centre_map], fun w hw hw' φ hφ => by
        rw [o₀.hecke h _ hw', r w hw hw' φ hφ]; simp only [map_lin, Polynomial.map_prod]⟩), e1, BoundedMeasures.L, ← θ.val_map _ _ _ (BoundedMeasures.over_germ_divTw (by rw [tr]; exact ov)) (by rwa [e2]), e2,
      θ.val_map _ _ _ (BoundedMeasures.over_germ_divTw (over_of_near o₀.1 le)) ov', BoundedMeasures.L]
  rw [← key h d hθ o₀ rfl un le (reg.imp_right fun r => ⟨r.1, r.2.1, fun w hw hw' φ hφ => Polynomial.map_injective g i (by
    simpa only [map_lin, ← Polynomial.map_prod, hecke_map h o₀.1 h₀ hw'] using r.2.2 w hw hw' φ hφ)⟩),
    key h' (.refl T) hθ' o (by rw [toTor_self, Pt.pull_id])
    (fun w hw a _ j => by rw [T.loc_of_not_mem hw, map_one, map_one]) le' (.inl rfl)]

omit [IsLocalRing R] in
theorem span_pair_le [PComplete p R] {μ ν : Iwasawa R T.LevelClassGroup} (h : μ ∣ ν) : Ideal.span {aug R _ ν, T.int ν F.dε} ≤ Ideal.span {aug R _ μ, T.int μ F.dε} := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm]
  exact Ideal.span_le.2 (Set.pair_subset (Ideal.mem_span_pair.2 ⟨aug R _ c, 0, by simp⟩) (Ideal.mem_span_pair.2 ⟨_, _, (int_dε_mul c μ).symm⟩))

end ArtinAllFields.AdicCompletionLimits
