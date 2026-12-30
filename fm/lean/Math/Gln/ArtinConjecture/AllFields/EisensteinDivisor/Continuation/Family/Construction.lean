import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.XiFunction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA Gal IsLocalRing Function Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {O A R Γ : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {Th : Theory E O} {j : Fin (n + 1)} (σ : Spot Th S j)

section
variable [PComplete p A] [IsCNL R] (x : Pt A Γ R) [IsLocalHom x]
include p

theorem chr_mem (a) : (x.chr a : R) - 1 ∈ maximalIdeal R := fun h => by
  rw [Pt.coe_chr, ← map_one x, ← map_sub] at h
  simpa using ((h.of_map x).map (aug A Γ)).map (x.comp (algebraMap A _))

variable [PComplete p R]

theorem small : Pt.Small p x.chr := ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, chr_mem x⟩

theorem local_ext (y : Pt A Γ R) (h : ∀ a, x (algebraMap _ _ a) = y (algebraMap A _ a)) (k : ∀ g, x (of A g) = y (of A g)) : x = y :=
  ringHom_ext' (maximalIdeal R) (PComplete.mem_maximalIdeal p R) (chr_mem x) h k

theorem germ_local : IsLocalHom (x.germ S.LevelClassGroup) := ⟨fun μ h => by rw [Pt.germ_apply] at h; exact .of_map (prodEquiv A Γ S.LevelClassGroup) _ (.of_map _ _ h)⟩

theorem pull_local {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (φ : Δ →ₜ* Γ) : IsLocalHom (x.pull φ) :=
  ⟨fun _ h => .of_map (push A φ) _ (.of_map x _ h)⟩

end

def pair (κ : S.Tor (j + 1) →ₜ* S.Tor (j + 1)) : Pt O (S.Tor (j + 1) × S.LevelClassGroup) σ.Λ :=
  (σ.δ.pull (((head S (j + 1) _).comp κ).coprod (S.glob j.succ)⁻¹)).map σ.π

theorem pair_fst (κ) : (pair σ κ).fst = (low σ).pull κ := by
  simp only [pair, Pt.map_pull, Pt.pull_pull]; congr 2; ext1; simp

variable (b) in
structure Pre [IsLocalRing R] (q : σ.Λ →+* R) [IsCNL A] (P : GPt F j A) (x₀ : Pt O (S.Tor (j + 1)) A) (f : Pt A S.LevelClassGroup R) : Prop where
  isLocalHom : IsLocalHom x₀
  lies : Lies b P (x₀.comp (algebraMap O _)) (f.comp (algebraMap A _)) ((low σ).map q)
  joint : ∃ κ : S.Tor (j + 1) →ₜ* S.Tor (j + 1), (∀ t, residue σ.Λ (σ.π (σ.δ.chr (head S _ _ (κ t)))) = residue σ.Λ (σ.π (σ.δ.chr (head S _ _ t)))) ∧
    (x₀.germ S.LevelClassGroup).map f = (pair σ κ).map q

variable {σ} [IsCNL A] [PComplete p A] {P : GPt F j A} {x₀ : Pt O (S.Tor (j + 1)) A} (H : Imports F Th n)

theorem Pre.twist {f} (h : Pre b σ (.id _) P x₀ f) : f.comp (mapCoeff S.LevelClassGroup (x₀.comp (algebraMap O _))) = (σ.δ.pull (S.glob j.succ)⁻¹).map σ.π := by
  obtain ⟨_, -, κ, -, e⟩ := h
  have : IsCNL (Iwasawa A S.LevelClassGroup) := SelmerMatrixPencil.isCompleteNoetherianLocal_iwasawa₃
  rw [local_ext (mapCoeff S.LevelClassGroup (x₀.comp (algebraMap O _))) (x₀.germ S.LevelClassGroup).snd (by simp [Pt.pull_apply]) (by simp [Pt.pull_apply, Pt.germ_of]),
    ← Pt.map, ← Pt.map_pull, e, Pt.map_id, pair, Pt.map_pull, Pt.pull_pull]
  congr 2; ext1; simp

theorem Pre.chr {f} (h : Pre b σ (.id _) P x₀ f) (c) : f (of A c) = σ.π (σ.δ.chr (S.glob j.succ c)⁻¹) := by
  have := RingHom.congr_fun h.twist (of O c)
  rwa [RingHom.comp_apply, mapCoeff_of, Pt.map_apply, Pt.pull_apply, push_of] at this

include H

theorem Pre.xi {f} (h : Pre b σ (.id _) P x₀ f) (η : S.LevelClassGroup →* ℤ_[p]ˣ) (s : ℕ) (ps : p ∣ s) (hη : ∀ g, (η (S.toCl g)).1 = 1 + s * F.dε g)
    (t : ∀ c, IsOfFinOrder c → η c = 1) : ∃ M : MatRep F.G (Fin (j + 1)) (Iwasawa A S.LevelClassGroup),
    (∀ g, M g = padicIntHom p A (η (S.toCl g)) • of A (S.toCl g) • (P.mat g).map (algebraMap A _)) ∧
    Ideal.span {σ.eis.L + s * σ.eis.L'} = (M.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f := by
  have : IsCNL (Iwasawa A S.LevelClassGroup) := SelmerMatrixPencil.isCompleteNoetherianLocal_iwasawa₃
  have one (R : Type) [CommRing R] [IsCNL R] [PComplete p R] (c) : padicIntHom p R (η c) - 1 ∈ maximalIdeal R := by
    rw [← S.toCl_out c, hη]
    simpa only [map_add, map_one, add_sub_cancel_left, map_mul, map_natCast] using
      Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast ps) (PComplete.mem_maximalIdeal p R))
  have ov := (Sh.near_low σ.eis_le σ.sp1).over le_rfl
  obtain ⟨y, fst, val, snd, res⟩ := exists_val (x := σ.δ.pull (head S (j + 1 + 1) _)) σ.θ (by rwa [Sh.head_trunc])
    ((Units.map (padicIntHom p σ.B).toMonoidHom).comp η) (one σ.B) s fun g => by simp [hη]
  rw [Sh.head_trunc] at fst
  have gl (c) : head S (j + 1 + 1) (n + 2) (S.glob (.last _) c) = S.glob j.succ c := Sh.head_emb (by omega) _ _
  have fst' : (y.map σ.π).fst = low σ := congrArg (Pt.map · σ.π) fst
  replace snd (c) : ((y.map σ.π).snd.chr c : σ.Λ) = σ.π (σ.δ.chr (S.glob j.succ c)⁻¹) * padicIntHom p _ (η c) :=
    (congrArg σ.π (snd c)).trans (by rw [Pt.chr_pull, map_inv (head S _ _), gl, map_mul]; exact congrArg _ (map_padicIntHom₂ σ.π _))
  have o : Th.IsPointOfSheet (y.map σ.π).fst := fst' ▸ on_low σ H.one
  have le : (y.map σ.π).fst.centre ≤ (σ.δ.pull (head S (j + 1) _)).centre := by rw [fst', Pt.centre_map]
  have k := (lies_comp h.lies.pt (algebraMap A (Iwasawa A S.LevelClassGroup))).2 h.lies
  rw [Pt.map_id, ← fst'] at k
  have := h.isLocalHom
  have := germ_local (S := S) x₀
  obtain ⟨M, hM, e⟩ := exists_xi k.pt.toIsFlagged k.pt.p_mem (fun _ _ _ q _ => (k.map q).above) σ.large k.chain H.one
    ((H.ih F (.inl rfl) S σ.deep σ.large j j.is_le).katz S ⟨le_rfl, fun _ a c => (c a).elim⟩ (fun _ a c => (c a).elim) σ.katz)
    o le (x₀.germ S.LevelClassGroup) (by
      obtain ⟨κ, hκ, e⟩ := h.joint
      refine (congrArg (Pt.map · (ResidueField.map σ.π)) res).trans ?_
      rw [e, Pt.pull_pull]
      refine Pt.pull_congr ((σ.δ.map σ.π).map (residue _)) fun a => Units.ext ?_
      have := congrArg (Pt.chr · a.1) (Sh.head_trunc (k := j + 1) σ.δ)
      have inv {N} (φ : S.LevelClassGroup →ₜ* S.Tor N) (c) : φ⁻¹ c = φ c⁻¹ := (map_inv φ c).symm
      simp only [Pt.chr_pull] at this
      simp only [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coprod_toFun, map_mul, Units.val_mul, Pt.coe_chr_map, hκ, this, inv, gl])
    (fun c m => by
      rw [snd, t c m, Units.val_one, map_one, mul_one]
      refine congrArg Units.val ((Pt.augIdeal_le_ker (σ.δ.map σ.π) (s := CommGroup.torsion (S.Tor (n + 2)))).1 (fun μ m => ?_) _ ((S.glob j.succ).toMonoidHom.isOfFinOrder m).inv)
      exact σ.ker.ge (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left m)))))
    ((Units.map (padicIntHom p _).toMonoidHom).comp η * univChar A S.LevelClassGroup)
    (fun c => by simpa only [mul_one] using! Ideal.mul_sub_mul_mem _ (one (Iwasawa A S.LevelClassGroup) c) (chr_mem (RingHom.id (Iwasawa A S.LevelClassGroup)) c))
    fun c => by rw [snd, ← h.chr, ← map_padicIntHom₂ f, mul_comm, ← map_mul]; rfl
  refine ⟨M, fun g => ?_, ?_⟩
  · rw [hM, GPt.mat_map, ← algebraMap_smul (Iwasawa A S.LevelClassGroup) (padicIntHom p A _), map_padicIntHom₂, ← mul_smul]; rfl
  · rw [← e, σ.θ.val_map S y σ.π (by rwa [fst]) (o.near.over le), val, σ.L_eq, σ.L'_eq, map_add, map_mul, map_natCast]

variable [IsLocalRing R] {q : σ.Λ →+* R} {f₀ : Pt A S.LevelClassGroup R} (h : Pre b σ q P x₀ f₀) (su : Surjective q) (std : b.ψ = 0)
include h su std

theorem Pre.lift {C : Type} [CommRing C] [IsCNL C] {i : C →+* σ.Λ} {x : Pt O (S.Tor (j + 1)) C} (hx : Th.IsPointOfSheet x) (si : Surjective ((residue _).comp i))
    (xi : x.map i = low σ) (const : ∀ a, ∃ c, q (i c) = f₀ (algebraMap A _ a)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : PComplete p B) (_ : PerfectField (ResidueField B)) (Q : GPt F j B) (x₁ f : _) (φ : B →+* A),
      Pre b σ (.id _) Q x₁ f ∧ (∀ a, ∃ c, i c = f (algebraMap B _ a)) ∧ IsLocalHom φ ∧ Q.map φ = P ∧ ∀ μ, q (f μ) = f₀ (mapCoeff _ φ μ) := by
  obtain ⟨_, l, κ, hκ, jt⟩ := h
  obtain ⟨𝒜, et⟩ := InitialPoints₂.exists_base (O := O) (n := j) (b := b) (S := S)
  have := FFinite.of_completeNoetherianLocal p O
  have := FFinite.of_completeNoetherianLocal p 𝒜.A
  obtain ⟨φ, _, φo, rfl⟩ : ∃ φ : 𝒜.A →+* A, IsLocalHom φ ∧ φ.comp (algebraMap O _) = x₀.comp (algebraMap O _) ∧ 𝒜.P.map φ = P := by
    obtain ⟨y, _, rfl⟩ := l.pt.exists_hom
    let _ := (x₀.comp (algebraMap O _)).toAlgebra
    obtain ⟨φ, e, -⟩ := InitialPoints₂.hom_of_etale 𝒜 et y
    obtain rfl : φ.toRingHom.comp 𝒜.ι = y := RingHom.ext e
    refine ⟨φ.toRingHom, ((local_hom_TFAE φ.toRingHom).out 1 3).2 ?_, φ.comp_algebraMap, rfl⟩
    rw [← 𝒜.max, ringJacobson_eq_maximalIdeal, Ideal.map_map]; exact map_maximalIdeal_le _
  rw [← φo, lies_comp (InitialPoints₂.isLocPt 𝒜), ← xi, Pt.map_map] at l
  have := IsLocalHom.of_surjective _ si
  have := isLocalHom_of_comp i (residue _)
  obtain ⟨r, hr⟩ := AdicCompletionLimits.exists_factor su ((le_maximalIdeal (RingHom.ker_ne_top q)).trans (ker_residue (R := σ.Λ)).ge)
  replace hr : r.comp q = residue _ := by first | exact hr | exact hr.symm
  have sr : Surjective (r.comp (q.comp i)) := by rwa [← hr] at si
  obtain ⟨D, _, _, s, d, ss, inj, e⟩ := exists_image (q.comp i)
  have e' (c) : d (s c) = q (i c) := RingHom.congr_fun e c
  obtain ⟨g, hg⟩ := exists_through inj (f₀.comp (algebraMap A _)) fun a => (const a).elim fun c h => ⟨s c, (e' c).trans h⟩
  have hg' (a) : d (g a) = f₀ (algebraMap A _ a) := RingHom.congr_fun hg a
  rw [← e] at l sr; rw [← hg] at l
  have sd : Surjective (r.comp d) := .of_comp (g := s) sr
  have := IsLocalHom.of_surjective r (.of_comp (g := d) sd)
  obtain ⟨f₁, e₁, l₁⟩ := exists_lift H.one (H.ih F (.inl rfl) S σ.deep σ.large j j.is_le).fills std ss sd hx (f₀ := g.comp φ)
    (.of_map (g := r.comp d) (l.map r) sd (CollisionDescent.torus_of_map l.pt σ.deep inj l.torus))
  have : IsCNL (Iwasawa 𝒜.A (S.Tor (j + 1))) := SelmerMatrixPencil.isCompleteNoetherianLocal_iwasawa₃
  obtain ⟨ψ, _, rfl, rfl⟩ : ∃ ψ : Pt 𝒜.A (S.Tor (j + 1)) A, IsLocalHom ψ ∧ ψ.comp (algebraMap _ _) = φ ∧ ψ.comp (mapCoeff _ (algebraMap O _)) = x₀ :=
    ⟨.ofChr φ x₀.chr, pt_local _ φ (Pt.ofChr_algebraMap _) fun a => by rw [Pt.ofChr_of _ (small x₀)]; exact chr_mem x₀ a, RingHom.ext (Pt.ofChr_algebraMap _),
      RingHom.ext fun μ => by rw [RingHom.comp_apply, Pt.ofChr_mapCoeff, φo, Pt.ofChr_chr _ (small x₀)]⟩
  obtain ⟨y, y₁, y₂⟩ : ∃ y : Pt (Iwasawa O (S.Tor (j + 1))) S.LevelClassGroup σ.Λ, (∀ μ, y (prodEquiv _ _ _ μ) = pair σ κ μ) ∧
      ∀ μ, f₀ (mapCoeff _ (ψ.comp (mapCoeff _ (algebraMap O _))) μ) = q (y μ) :=
    ⟨(pair σ κ).comp (prodEquiv _ _ _).symm.toAlgHom.toRingHom, by simp, fun μ => by
      simpa [Pt.map_apply, Pt.germ_apply] using RingHom.congr_fun jt ((prodEquiv _ _ _).symm μ)⟩
  have y₃ (μ) : y (algebraMap _ _ μ) = i (x.pull κ μ) := by
    rw [← prodEquiv_push_inl, y₁, ← Pt.pull_apply, ← Pt.fst, pair_fst, ← xi]; rfl
  obtain ⟨f₂, rfl, x₂, e₂⟩ := exists_iwasawa_point_joint_lift ss sd (algebraMap O _) f₁ (x.pull κ) (g.comp ψ)
    (fun c => by rw [Pt.pull_apply, AlgHom.commutes]; exact RingHom.congr_fun (l₁.torus.chars l₁.pt.p_mem).2 c) (RingHom.congr_fun e₁.symm)
    fun μ => inj (by rw [e', ← y₃, ← y₂, mapCoeff_algebraMap, ← hg']; rfl)
  obtain ⟨f, a₃, x₃, e₃⟩ := exists_iwasawa_point_joint_lift su (r := r) (.of_comp (g := d) sd) (mapCoeff _ (algebraMap O _)) (i.comp f₂) y (f₀.comp (mapCoeff _ ψ))
    (fun μ => by rw [y₃, ← x₂]; rfl) (fun c => by
      rw [RingHom.comp_apply, mapCoeff_algebraMap, ← hg', RingHom.comp_apply, ← e']; exact congrArg d (RingHom.congr_fun e₂.symm c))
    fun μ => by rw [← y₂, RingHom.comp_apply, mapCoeff_mapCoeff]
  refine ⟨Iwasawa 𝒜.A (S.Tor (j + 1)), _, ‹_›, inferInstance, perfect_iwasawa, 𝒜.P.map (algebraMap _ _), mapCoeff _ (algebraMap O _), f, ψ,
    ⟨inferInstance, ?_, κ, hκ, RingHom.ext fun μ => ?_⟩, fun a => ⟨f₂ a, RingHom.congr_fun a₃.symm a⟩, ‹_›, rfl, RingHom.congr_fun e₃⟩
  · rw [a₃, Pt.map_id, ← xi, show (mapCoeff (S.Tor (j + 1)) (algebraMap O 𝒜.A)).comp (algebraMap O _) = (algebraMap 𝒜.A _).comp (algebraMap O _) from
      RingHom.ext (mapCoeff_algebraMap _), lies_comp l₁.pt]
    exact l₁.map i
  · rw [Pt.map_id, Pt.map_apply, Pt.germ_apply, ← y₁, ← x₃, RingHom.comp_apply]

theorem Pre.exists_family (base : F.IsBase (n + 2) b.A) (indep : ∀ a : Fin (n + 2) → ℤ, (∀ g, F.ε g = 1 → ∏ i, σ.χ i g ^ a i = 1) → a = 0)
    (const : ∀ (C : Type) [CommRing C] [IsCNL C] (i : C →+* σ.Λ) (x : Pt O (S.Tor (j + 1)) C), Surjective ((residue _).comp i) →
      x.map i = low σ → ∀ a, ∃ c, q (i c) = f₀ (algebraMap A _ a)) :
    ∃ (fam : σ.Family b) (φ : fam.A →+* A), IsLocalHom φ ∧ fam.P.map φ = P ∧ ∀ μ, q (fam.f μ) = f₀ (mapCoeff _ φ μ) := by
  obtain ⟨C, _, _, i, x, hx, si, xi, der, min⟩ := exists_const σ H.one
  obtain ⟨B, _, _, _, _, Q, x₁, f, φ, k, c, out⟩ := h.lift H su std hx si xi (const C i x si xi)
  choose c hc using c
  obtain ⟨ρ, rep, ρ_eq⟩ := exists_rep k.lies.pt.toIsFlagged k.lies.pt.p_mem
  obtain ⟨η, hη⟩ : ∃ η : S.LevelClassGroup →* ℤ_[p]ˣ, ∀ g, η (S.toCl g) = F.ε g := ⟨QuotientGroup.lift _ F.ε S.has_ε, fun _ => rfl⟩
  obtain ⟨M, hM, L⟩ := k.xi H 1 0 (dvd_zero _) (by simp) fun _ _ => rfl
  obtain ⟨M₁, hM₁, L₁⟩ := k.xi H η F.q (F.q_spec.elim fun _ h => h.2 ▸ dvd_pow_self p h.1.ne') (fun g => by rw [hη, F.ε_eq]) fun a fin => by
    obtain ⟨c, m, -, -, e, -⟩ := F.exists_cyc
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 (m S)
    rw [← S.toCl_out a, hη, ← e, hf, S.toCl_out, (f.isOfFinOrder fin).eq_one']; rfl
  simp only [MonoidHom.one_apply, Units.val_one, map_one, one_smul] at hM
  have U := H.one.hypU σ.large
  exact ⟨{
    A := B, ρ, M, M₁, f, f1 := σ.f1, l1 := σ.large.l1, deep := σ.deep, p_eq := σ.p_eq, q_eq := σ.q_eq, rep, ι := _, P := Q, std, base, indep, ρ_eq
    smooth := σ.smooth H.one
    M_eq g := by rw [hM, ρ_eq]
    M₁_eq g := by rw [hM, hM₁, hη]
    L_eq := by rw [← L, Nat.cast_zero, zero_mul, add_zero]
    L₁_eq := by rw [← L₁, Eis.L₁, σ.q_eq]
    der_const a x := hc x ▸ der a _
    der_chr a g := by
      have e := σ.der_eq a j.succ _ g (U.artin_section _)
      have u : f (of B (S.toCl g)) * σ.π (σ.δ.chr (S.emb j.succ (S.sec (S.toCl g)))) = 1 := by
        rw [k.chr, ← map_mul, map_inv]; exact (congrArg σ.π (Units.inv_mul _)).trans σ.π.map_one
      rw [if_pos le_rfl] at e
      refine (e.mul_left (-f (of B (S.toCl g)) ^ 2)).trans (dvd_of_eq ?_)
      rw [f.coe_chr, (σ.eis.der a).leibniz_of_mul_eq_one u, smul_eq_mul]
      linear_combination -((S.kummerClass a g).val * f (of B (S.toCl g))) * u
    pt := k.lies.pt, torus := k.lies.torus, above := k.lies.above, twist := k.twist
    joint := ⟨x₁, k.joint.imp fun _ h => ⟨k.isLocalHom, rfl, h⟩⟩
    const R _ _ i' x s e a := hc a ▸ min R i' x s e _
    spans := span_map k.lies.spans (residue _) }, φ, out⟩

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
