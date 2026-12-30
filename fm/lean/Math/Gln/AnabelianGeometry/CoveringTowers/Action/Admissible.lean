import Gln.AnabelianGeometry.CoveringTowers.Action.Intertwiner

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {U U₀ U₁ : Cover X} {e e' : X.group}
  (R : ∀ U : Cover X, Realization (V.interpolant U.subgroup))

def frattiniInf (U : Cover X) (n : ℕ) : Cover X := U.inf (Cover.frattini X n)

theorem frattiniInf_succ_le (U : Cover X) (n : ℕ) :
    (frattiniInf U (n + 1)).subgroup ≤ (frattiniInf U n).subgroup :=
  inf_le_inf_left _ (Cover.frattini_antitone n.le_succ)

theorem Carries.frattiniInf (he : Carries e U.subgroup U₀.subgroup) (n : ℕ) :
    Carries e (frattiniInf U n).subgroup (frattiniInf U₀ n).subgroup :=
  fun x hx => ⟨he x hx.1, Carries.of_normal (Cover.frattini X n).subgroup e x hx.2⟩

def intertwiner (U U₀ : Cover X) (e : X.group) : (R U).complex.module → (R U₀).complex.module :=
  Classical.epsilon (IsIntertwiner R U U₀ e)

def frattiniMap (U : Cover X) : ∀ n, (R (frattiniInf U n)).complex.module → (R U).complex.module
  | 0 => intertwiner R _ U 1
  | n + 1 => frattiniMap U n ∘ intertwiner R _ _ 1

structure IsAdmissible (U U₀ : Cover X) (e : X.group)
    (φ : (R U).complex.module → (R U₀).complex.module) : Prop extends IsIntertwiner R U U₀ e φ where
  exists_lift : ∀ n, ∃ ψ, IsIntertwiner R (frattiniInf U n) (frattiniInf U₀ n) e ψ ∧
    Proportional (φ ∘ frattiniMap R U n) (frattiniMap R U₀ n ∘ ψ)

section Closure

variable {R} {φ : (R U).complex.module → (R U₀).complex.module}

theorem IsAdmissible.comp {φ'} (hφ' : IsAdmissible R U₀ U₁ e' φ') (hφ : IsAdmissible R U U₀ e φ) :
    IsAdmissible R U U₁ (e' * e) (φ' ∘ φ) := by
  refine ⟨hφ'.1.comp hφ.1, fun n => ?_⟩
  obtain ⟨ψ, hψ, h⟩ := hφ.exists_lift n
  obtain ⟨ψ', hψ', h'⟩ := hφ'.exists_lift n
  refine ⟨_, hψ'.comp hψ, ?_⟩
  rw [Function.comp_assoc]
  refine (h.comp_left hφ'.isSemilinear).trans ?_
  rw [← Function.comp_assoc, ← Function.comp_assoc]
  exact h'.comp_right ψ

theorem IsAdmissible.smul (hφ : IsAdmissible R U U₀ e φ) {u : Iwasawa p (Layer U₀.subgroup)}
    (hu : IsUnit u) : IsAdmissible R U U₀ e fun v => u • φ v :=
  ⟨hφ.1.smul hu, fun n => (hφ.exists_lift n).imp fun _ h => ⟨h.1, .trans (.symm ⟨u, hu, fun _ => rfl⟩) h.2⟩⟩

end Closure

variable (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
include h hk hV

theorem isIntertwiner_intertwiner (he : Carries e U.subgroup U₀.subgroup) :
    IsIntertwiner R U U₀ e (intertwiner R U U₀ e) :=
  Classical.epsilon_spec (exists_isIntertwiner R h hk hV he)

theorem isIntertwiner_frattiniMap (U : Cover X) (n : ℕ) :
    IsIntertwiner R (frattiniInf U n) U 1 (frattiniMap R U n) := by
  induction n with
  | zero => exact isIntertwiner_intertwiner R h hk hV (.of_le inf_le_left)
  | succ n ih => exact ih.comp_one (isIntertwiner_intertwiner R h hk hV (.of_le (frattiniInf_succ_le U n)))

variable {R} {φ φ' : (R U).complex.module → (R U₀).complex.module}

theorem IsIntertwiner.isAdmissible (hφ : IsIntertwiner R U U₀ e φ)
    (hab : Carries e⁻¹ (derived U₀.subgroup 1) U.subgroup) : IsAdmissible R U U₀ e φ := by
  have rung (n) := isIntertwiner_intertwiner R h hk hV (hφ.carries.frattiniInf n)
  have step (U n) := isIntertwiner_intertwiner R h hk hV (.of_le (frattiniInf_succ_le U n))
  have side := isIntertwiner_frattiniMap R h hk hV
  refine ⟨hφ, fun n => ⟨_, rung n, ?_⟩⟩
  induction n with
  | zero =>
    refine (hφ.comp_one (side U 0)).proportional h ((side U₀ 0).one_comp (rung 0)) fun x hx =>
      ⟨hab x hx, ?_⟩
    rw [Cover.frattini_zero]
    exact U.le_kernel (hab x hx)
  | succ n ih =>
    have square := ((rung n).comp_one (step U n)).proportional h ((step U₀ n).one_comp (rung (n + 1)))
      fun x hx => ⟨hab x (derived_mono inf_le_left 1 hx),
        Carries.of_normal (Cover.frattini X (n + 1)).subgroup _ x
          (Cover.derived_frattini_le n (derived_mono inf_le_right 1 hx))⟩
    rw [frattiniMap, frattiniMap, ← Function.comp_assoc φ]
    refine (ih.comp_right _).trans ?_
    rw [Function.comp_assoc, Function.comp_assoc]
    exact square.comp_left (side U₀ n).isSemilinear

theorem IsIntertwiner.isAdmissible_self {φ} (hφ : IsIntertwiner R U U e φ) : IsAdmissible R U U e φ :=
  hφ.isAdmissible h hk hV fun x hx =>
    Carries.of_normalizer (inv_mem hφ.carries.mem_normalizer_cover) x (derived_le U.isClosed 1 hx)

variable (R) in
theorem exists_isAdmissible (he : Carries e U.subgroup U₀.subgroup) : ∃ φ, IsAdmissible R U U₀ e φ := by
  refine he.induction_cover (P := fun W => ∃ φ, IsAdmissible R U W e φ) ?_ fun W W₀ hle hp ⟨φ, hφ⟩ => ?_
  · refine ⟨_, (isIntertwiner_intertwiner R h hk hV (U.conj_mem_conj e)).isAdmissible h hk hV
      fun x hx => ?_⟩
    simpa using U.mem_conj.1 (derived_le (U.conj e).isClosed 1 hx)
  · have hψ := (isIntertwiner_intertwiner R h hk hV (.of_le hle)).isAdmissible h hk hV
      (by rw [inv_one]; exact .of_le (Cover.derived_le_of_relIndex_eq hle hp))
    exact ⟨_, one_mul e ▸ hψ.comp hφ⟩

theorem IsAdmissible.proportional (hφ : IsAdmissible R U U₀ e φ) (hφ' : IsAdmissible R U U₀ e φ') :
    Proportional φ φ' := by
  obtain ⟨n, hn⟩ := U.exists_frattini_le
  obtain ⟨ψ, hψ, hlift⟩ := hφ.exists_lift n
  obtain ⟨ψ', hψ', hlift'⟩ := hφ'.exists_lift n
  have side := isIntertwiner_frattiniMap R h hk hV
  have bottom := hψ.proportional h hψ' fun x hx =>
    have hx' := Carries.of_normal (Cover.frattini X n).subgroup e⁻¹ x
      (derived_le (frattiniInf U₀ n).isClosed 1 hx).2
    ⟨hn hx', hx'⟩
  obtain ⟨u, hu, heq⟩ := (hlift.trans (bottom.comp_left (side U₀ n).isSemilinear)).trans hlift'.symm
  obtain ⟨f, hf⟩ := (side U n).transition
  rw [← hf] at heq
  exact ⟨u, hu, congrFun
    (f.eq_of_comp_eq hφ'.isSemilinear (hφ.isSemilinear.smul u) hφ.carries.isOpen_range heq)⟩

end MainClauses.AnabelianReciprocity.Tower.Action
