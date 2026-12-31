import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing BlockStep₂ BlockStep₂.Dv
open CyclicPatchedModules (integ IsLetter)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O B : Type} [CommRing O] [IsCNL O] [PComplete p O] [CommRing B] [IsCNL B] [PComplete p B]
  {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {f f' : F.G → ℤ_[p]} {α α' : F.G → ZMod p}

variable (S f α) in
structure Red : Prop where
  cont : Continuous (f ∘ S.out)
  lc : Lc S α
  eq : ∀ g, α (toG S g).out = (f g).toZMod

theorem Red.mul (h : Red S f α) (k : Red S f' α') : Red S (f * f') (α * α') := ⟨h.1.mul k.1, h.2.mul k.2, by simp [h.3, k.3]⟩
theorem red_one : Red S 1 1 := ⟨continuous_const, lc_one, by simp⟩

theorem red_cls (h : S.IsFn f) (c : Dv.Cls S α) (e : ∀ g, α g = (f g).toZMod) : Red S f α :=
  ⟨h.continuous, c.lc, fun g => by obtain ⟨φ, rfl⟩ := c.hom; simp [← e]⟩

theorem cls_hom (h : f ∈ S.homs ℤ_[p]) : Dv.Cls S fun g => (f g).toZMod := ⟨by simp [h.1], fun g o => by
  obtain ⟨φ, e⟩ := S.mem_homs_iff.1 h
  rw [e, (φ.isOfFinOrder (toG_eq_one_iff.1 o)).eq_one']; exact map_zero _⟩

theorem exists_meas (pair : IsPair S ρ χ) {q : MatRep F.G (Fin n) B} (r : q.IsRep B S.set) {Ξ}
    (h : (q.twistBy S.toCl).selmerDetIdeal (Iwasawa B S.LevelClassGroup) S.set (S.set \ E.P) = .span {Ξ}) (j : B →+* O) [IsLocalHom j] (eq : ∀ g i k, j (q g i k) = (χ g)⁻¹.1 * ρ g i k) :
    ∃ μ, Associated μ (xi S ρ) ∧ ∀ {f α}, Red S f α → der χ μ α = j (S.int Ξ f) := by
  obtain ⟨e, he, -⟩ := pair.exists_shift le_rfl
  let φ := (push O (ClassGroupModTorsion.mk S)).toRingHom.comp (mapCoeff S.LevelClassGroup j)
  refine ⟨e.symm (φ Ξ), ?_, fun {f α} k => ?_⟩
  · have : IsCNL (Iwasawa B S.LevelClassGroup) := {}
    have : IsLocalHom φ := ⟨fun _ u => (isLocalHom_mapCoeff j).1 _ ((isLocalHom_push (p := p) (ClassGroupModTorsion.mk S)).1 _ u)⟩
    have : IsLocalHom e.toAlgHom.toRingHom := ⟨fun _ u => by simpa using u.map e.symm⟩
    have bal := IsBalanced.xi F.le S.isLevel
    have r : (q.twistBy S.toCl).IsRep (Iwasawa B S.LevelClassGroup) S.set :=
      (r.localHom (algebraMap B (Iwasawa B S.LevelClassGroup))).twist_cl (χ := univChar B S.LevelClassGroup) (R.Main.isCont_univChar (p := p))
    have o (g) : e (of O (toG S g)) = (χ g)⁻¹.1 • of O (toG S g) := ext_integ fun l h => by
      have k : IsLetter fun g : ClassGroupModTorsion S => l g * χ⁻¹ g.out := h.mul (by simpa only [cs_one, one_mul] using letter_der pair lc_one)
      rw [he _ _ h, k.integ_of, h.integ_linear.map_smul, h.integ_of, MonoidHom.inv_apply, div_eq_one.1 ((χ.map_div _ g).symm.trans (pair.level _ (by simp)))]
      exact mul_comm ..
    have a := (ArtinAllFieldsProofs.MeasuresModuloTorsion.isRep_twistBy_toG pair.rep).selmerDetGenerator_localHom bal e.toAlgHom.toRingHom
    rw [show (ρ.twistBy (toG S)).map e.toAlgHom.toRingHom = (q.twistBy S.toCl).map φ from MonoidHom.ext fun g => Matrix.ext fun _ _ => by
      simp [MatRep.twistBy_apply, φ, o, eq, Algebra.smul_def, show ClassGroupModTorsion.mk S (S.toCl g) = toG S g from rfl]; ring] at a
    exact ((((Fitting.associated_of_span_eq ((r.span_selDet bal).trans h)).symm.map φ).trans ((r.selmerDetGenerator_localHom bal φ).symm.trans a)).map e.symm).trans
      (.of_eq (e.symm_apply_apply _))
  have l := CyclicPatchedModules.isLetter_padicIntHom_comp (Λ := B) k.cont
  refine (he _ _ k.lc.letter).symm.trans ?_
  rw [e.apply_symm_apply, Fld.Lev.int, ← CyclicPatchedModules.integral_padicIntHom_comp _ k.cont, ← l.integ_map]
  refine ((k.lc.letter (O := O)).integ_push (ClassGroupModTorsion.mk S) _).trans (congrArg _ (funext fun c => ?_))
  have a := k.eq (S.out c)
  rw [show toG S (S.out c) = ClassGroupModTorsion.mk S c from congrArg _ (S.toCl_out c)] at a
  obtain ⟨x, d⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le (PadicInt.toZMod_spec (f (S.out c))))
  have := congrArg (fun x => j (padicIntHom p B x)) d
  simp only [ZMod.cast_eq_val, map_sub, map_mul, map_natCast, pair.char, zero_mul, sub_eq_zero, ← a] at this
  exact this.symm

variable [IsDomain O] (pair : IsPair S ρ χ) {Ξ : Iwasawa B S.LevelClassGroup} {j : B →+* O} (inj : Function.Injective j)
  (H : ∃ μ, Associated μ (xi S ρ) ∧ ∀ {f α}, Red S f α → der χ μ α = j (S.int Ξ f)) {V : Set S.H}
include pair inj H

theorem simple_easy (h : S.int Ξ 1 ≠ 0 ∨ S.int Ξ F.dε ≠ 0) : BlockStep₂.Simple S ρ χ V := by
  obtain ⟨μ, as, d⟩ := H
  simp only [← map_ne_zero_iff j inj, ← d red_one, ← d (red_cls S.isFn_dε cls_σ fun _ => rfl)] at h
  have c : Case χ F.σ True μ := fun z => ⟨h.resolve_left (· z), (absurd · (h.resolve_left (· z)))⟩
  exact imp_iff_not_or.1 fun z => .inl ((c.assoc pair cls_σ as).1 z).1

theorem simple_hard (l : S.Large) (m : f ∈ S.homs ℤ_[p]) (m' : f' ∈ S.homs ℤ_[p]) (ne : S.int Ξ f ≠ 0)
    (h : S.int Ξ f * S.int Ξ (F.dε * f') ≠ S.int Ξ f' * S.int Ξ (F.dε * f)) {a} (u : a ∈ S.U) (k : S.kummerClass a = fun g => (f g).toZMod) (v : a ∈ V) : BlockStep₂.Simple S ρ χ V := by
  obtain ⟨μ, as, d⟩ := H
  have σ := red_cls S.isFn_dε cls_σ fun _ => rfl
  have r {f} (m : f ∈ S.homs ℤ_[p]) := red_cls (S.isFn_of_mem m) (cls_hom m) fun _ => rfl
  have c : Case χ (fun g => (f g).toZMod) True μ := fun _ => ⟨by rwa [d (r m), map_ne_zero_iff j inj], fun _ => ⟨trivial, _, cls_hom m', by
    rwa [d (r m), d (r m'), d (σ.mul (r m)), d (σ.mul (r m')), ← map_mul, ← map_mul, inj.ne_iff]⟩⟩
  have c := (c.assoc pair (cls_hom m) as).1
  rw [← k] at c
  refine imp_iff_not_or.1 fun z => imp_iff_not_or.1 fun s => ⟨a, ⟨⟨u, fun g t => k ▸ (cls_hom m).2 g (toG_eq_one_iff.2 t)⟩, v⟩, (c z).1, ?_⟩
  obtain ⟨-, β, c, n⟩ := (c z).2 s
  obtain ⟨b, u, rfl⟩ := c.exists_kummer_eq l
  exact ⟨b, u, n⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
