import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds.Surjectivity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.Acyclicity
noncomputable section
namespace ArtinSoluble.R
open DiscreteCohomology Setting Bounds
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {T : D.Tower} {lam : ℤ_[p]ˣ} {𝔫 : Ideal A}

theorem Bounds.frame_isH1_iff_mem_chars {n : ℕ} {k : Type} [AddCommGroup k] [Module A k] (B : D.Adm n) {ψ : D.GK → k} :
    (D.frame n lam).IsH1 B ψ ↔ ψ ∈ B.L.chars A k := by
  have m {g : D.GK} := B.L.mem_sub_inf_basisVectorStabilizer (g := g)
  constructor
  · rintro ⟨⟨mul, O, hO, h0⟩, tame⟩
    obtain ⟨O', hO', sub⟩ := (mem_nhds_subtype _ _ _).1 hO
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hO')
    exact ⟨⟨⟨U, fun a u ha hu h => by rw [mul a (m.2 ha) u (m.2 hu), h0 u (m.2 hu) (sub (interior_subset (s := O') (hU h))), add_zero]⟩,
      fun a b ha hb => mul a (m.2 ha) b (m.2 hb)⟩, fun w hw g hI hg => tame g (m.2 hg) ⟨w, hw, hI⟩⟩
  · intro h
    obtain ⟨Z, -, hZ⟩ := exists_zeros (B.L.U ⊓ D.K1) h.1
    exact ⟨⟨fun a ha b hb => h.1.2 a b (m.1 ha) (m.1 hb), _, (Z.isOpen.preimage continuous_subtype_val).mem_nhds Z.one_mem,
      fun g _ hg => ((hZ g).1 hg).2⟩, fun g hg ⟨w, hw, hI⟩ => h.2 w hw g hI (m.1 hg)⟩

namespace GlobalTruth
variable {X : Cplx A D.GK (D.Adm T.n)} (t : GlobalTruth (D.frame T.n lam) X (A ⧸ 𝔫)) (hX : X.ModP (D.frame T.n lam) p)
  {B : D.Adm T.n}

theorem j_injective (hB : T.Bot B.L) {x y : X.d0.ker.obj B} (e : t.t0.j B x () = t.t0.j B y ()) : x = y :=
  sub_eq_zero.1 ((t.t0.null_iff (B := B) hB.bottom.hasBottom _).2 fun _ _ => by rw [map_sub]; exact sub_eq_zero.2 e)

include t hX

theorem ρ_eq (hB : T.Bot B.L) (g : D.GK) (x : X.d0.ker.obj B) : X.d0.ker.ρ B g x = x := by
  have h1 (g g' : D.GK) (hg : D.rot g = 0) (h : B.L.IsLam lam g g') : g' ∈ (X.d0.ker.ρ B).ker :=
    LinearMap.ext fun x => t.j_injective hB (t.t0.j_ρ (B := B) hB.bottom.hasBottom g hg g' h x () trivial)
  have h2 (g : D.GK) (hg : (g : 𝔾 p) ∈ D.Kω) : g ∈ (X.d0.ker.ρ B).ker := by
    obtain ⟨b, hb, e, -⟩ := hB.bottom.isAnticyclotomic.abelian.exists_rot (-D.rot g)
    lift b to D.GK using B.L.le_K hb
    have m : ((g * b : D.GK) : 𝔾 p) ∈ D.K1 := D.mem_K1.2 ⟨D.Kω.mul_mem hg (B.L.le_Kω hb), by simp [D.rot_mul_Kω hg (D.K_le_F b.2), e]⟩
    obtain ⟨n, hn⟩ := B.L.exists_isLam lam
    obtain ⟨l, k, hl, e⟩ := Iota.exists_root lam B.L n _ m
    have mk := D.mem_K1.1 (D.K1.pow_mem m k)
    exact (Subgroup.mul_mem_cancel_right _ (LinearMap.ext fun x => Subtype.ext (hX.fix0 B b hb x.1))).1
      (h1 ((g * b) ^ k) _ mk.2 (hn l hl _ _ (.inl mk.1) e))
  suffices g ∈ (X.d0.ker.ρ B).ker from LinearMap.congr_fun this x
  rcases Int.units_eq_one_or (D.ω g) with h | h
  · exact h2 g (D.mem_Kω.2 ⟨g.2, h⟩)
  · exact (Subgroup.mul_mem_cancel_right _ (h1 D.σK _ D.rot_σ (B.L.isLam_σ lam))).1 (h2 _ (D.mem_Kω.2 ⟨(g * D.σK).2, by simp [h]⟩))

theorem invariants : ∃ v₀ : X.V T.dir, (∀ g, X.ρV T.dir g v₀ = v₀) ∧ (∀ a : A, a • v₀ = 0 → a ∈ 𝔫) ∧
    ∀ B, T.Bot B → ∀ v ∈ Z0 (X.ρV T.dir) B.U, ∃ a : A, a • v₀ = v := by
  obtain ⟨B, hB⟩ : ∃ B : D.Adm T.n, T.Bot B.L := let ⟨_, h, _⟩ := T.exists_bot; ⟨h.adm, h⟩
  obtain ⟨x, hx⟩ := t.t0.surj (B := B) hB.bottom.hasBottom 1 trivial
  have hx (a : A) : t.t0.j B (a • x) () = Ideal.Quotient.mk 𝔫 a := by
    rw [map_smul, Pi.smul_apply, hx () trivial]; simp [Algebra.smul_def]
  have hi := hX.inj0 t.t0
  refine ⟨X.d0.ker.of T.dir B x, fun g => by rw [X.d0.ker.limρ_of hB.over.mem_dir, t.ρ_eq hX hB], fun a ha => ?_, fun B' hB' v hv => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hx, show a • x = 0 from hi.of_injective hB.over.mem_dir (by rw [map_smul, ha, map_zero]), map_zero]; rfl
  · obtain ⟨B'', e, y, rfl⟩ := hX.exists_of_Z0 hi (hB.inf hB') fun g hg => hv g hg.2
    have l : B ≤ B'' := e.le.trans inf_le_left
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t.t0.j B'' y ())
    rw [← hx, ← t.t0.j_res l hB.bottom.hasBottom e.bot.bottom.hasBottom _ _ trivial] at ha
    exact ⟨a, by rw [← t.j_injective e.bot ha, X.d0.ker.of_res hB.over.mem_dir e.bot.over.mem_dir, map_smul]⟩

def iota (hp : (p : A) ∈ 𝔫) (hk : ∀ a ∈ 𝔫, ∀ L (x : X.C0.obj L), a • x = 0) : Iota T lam 𝔫 (X.ρV T.dir) where
  rel B h ψ := ∃ (hB : T.Bot B) (z : X.d1.ker.obj hB.adm), Cplx.Infl (F := D.frame T.n lam) X T.dir hB.adm h z ∧
    ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → (g : 𝔾 p) ∈ D.K1 → t.t1.j hB.adm z g = ψ g
  p_mem := hp
  kills a ha v := Sys.lim_induction v fun L _ x => by rw [← map_smul, show a • x = 0 from Subtype.ext (hk a ha L x.1), map_zero]
  isModule := hX.isModule
  invariants := t.invariants hX
  bot r := r.1
  cocycle := fun ⟨hB, _, r, _⟩ => Cplx.Infl.cocycle (B := hB.adm) hX r
  char {B _ ψ} := fun ⟨hB, z, _, e⟩ => by
    have h := (frame_isH1_iff_mem_chars (A := A) hB.adm).1 (t.t1.condition_apply_j (B := hB.adm) hB.bottom.hasBottom z)
    have e (g : D.GK) (hg : (g : 𝔾 p) ∈ B.U.toSubgroup ⊓ D.K1.toSubgroup) := e g hg.1 hg.2
    exact ⟨⟨h.1.1.imp fun U hU a u ha hu m => by rw [← e a ha, ← e (a * u) (mul_mem ha hu), hU a u ha hu m],
      fun a b ha hb => by rw [← e a ha, ← e b hb, ← e (a * b) (mul_mem ha hb), h.1.2 a b ha hb]⟩,
      fun w hw g hI hg => e g hg ▸ h.2 w hw g hI hg⟩
  congr := fun ⟨hB, z, r, e⟩ e1 e2 => ⟨hB, z, r.congr e1, fun g a b => (e g a b).trans (e2 g a b)⟩
  add := fun ⟨hB, z, r, e⟩ ⟨_, z', r', e'⟩ => ⟨hB, _, r.add r', fun g a b => by rw [map_add, Pi.add_apply, e g a b, e' g a b]; rfl⟩
  smul := fun c ⟨hB, z, r, e⟩ => ⟨hB, _, r.smul c, fun g a b => by rw [map_smul, Pi.smul_apply, e g a b]; rfl⟩
  anti {_ B' _ _} := fun ⟨hB, z, r, e⟩ hB' l => ⟨hB', _, r.res (B' := hB'.adm) hB' l, fun g a b =>
    (t.t1.j_res (B := hB.adm) (B' := hB'.adm) l hB.bottom.hasBottom hB'.bottom.hasBottom z g (B'.mem_sub_inf_basisVectorStabilizer.2 ⟨a, b⟩)).trans (e g (l a) b)⟩
  conj {B _ _} := fun ⟨hB, z, r, e⟩ => (B.exists_isLam lam).imp fun n hn l hl g g' hg hg' => ⟨hB, _, r.conj g', fun x a b => by
    have a' : ((g⁻¹ * x * g : D.GK) : 𝔾 p) ∈ B.U := Subgroup.Normal.conj_mem' (H := B.sub) inferInstance x a g
    have b' : ((g⁻¹ * x * g : D.GK) : 𝔾 p) ∈ D.K1 := Subgroup.Normal.conj_mem' (H := D.layerK1.sub) inferInstance x b g
    refine (congrArg _ (by group)).trans ((t.t1.j_ρ (B := hB.adm) hB.bottom.hasBottom g (D.mem_K1.1 hg).2 g'
      (hn l hl g g' (.inl (D.K1_le_Kω hg)) hg') z _ (B.mem_sub_inf_basisVectorStabilizer.2 ⟨a', b'⟩)).trans (e _ a' b'))⟩
  eq_zero {B _} := fun ⟨hB, z, r, e⟩ g a b => e g a b ▸
    (t.t1.null_iff (B := hB.adm) hB.bottom.hasBottom z).1 (r.null_of_zero hX (hX.inj0 t.t0)) g (B.mem_sub_inf_basisVectorStabilizer.2 ⟨a, b⟩)
  inj {B _} := fun ⟨hB, z, r, e⟩ => r.mem_B1 (B := hB.adm) hX ((t.t1.null_iff (B := hB.adm) hB.bottom.hasBottom z).2 fun g hg =>
    (B.mem_sub_inf_basisVectorStabilizer.1 hg).elim (e g))
  large s := by
    obtain ⟨L, hL, hs⟩ := X.d0.ker.exists_of_finset s
    obtain ⟨B₀, o⟩ := Tower.mem_dir.1 hL
    refine ⟨LinearMap.range (X.d0.ker.of T.dir L), B₀, L.L, o, hs, ?_, ?_, ?_, fun B l hB h hh hv => ?_⟩
    · rintro _ ⟨x, rfl⟩; exact hX.of_mem_Z0 hL x
    · rintro g _ ⟨x, rfl⟩; exact ⟨_, (X.d0.ker.limρ_of hL g x).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨o.bot, 0, Cplx.infl_coboundary (B := o.bot.adm) o x, fun _ _ _ => by rw [map_zero]⟩
    have o' : T.Over hB.adm.L (L ⊔ hB.adm).L := o.mono hB l
    obtain ⟨z, r⟩ := hX.exists_infl_of_over (hX.inj0 t.t0) o' hh fun g _ =>
      let ⟨x, e⟩ := hv g; ⟨_, (X.d0.ker.of_res hL o'.mem_dir le_sup_left x).trans e⟩
    exact ⟨_, hB, z, r, fun _ _ _ => rfl⟩

theorem botDies (hp : (p : A) ∈ 𝔫) (kills : ∀ a ∈ 𝔫, ∀ L (x : X.C0.obj L), a • x = 0)
    (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) : X.BottomClassesVanish T := by
  obtain ⟨e, B₀, hB₀, full⟩ := (t.iota hX hp kills).exists_full hk
  refine Cplx.botDies_of_infl (lam := lam) fun B hB z => ?_
  have hB' := hB.inf hB₀
  have l : B ≤ hB'.adm := Adm.le_def.2 inf_le_left
  obtain ⟨h, _, z', r, e⟩ := (full _ inf_le_right hB').onto _
    ((frame_isH1_iff_mem_chars hB'.adm).1 (t.t1.condition_apply_j (B := hB'.adm) hB'.bottom.hasBottom (X.d1.ker.res l z)))
  obtain ⟨y, hy⟩ := (t.t1.null_iff (B := hB'.adm) hB'.bottom.hasBottom (X.d1.ker.res l z - z')).2 fun g hg => by
    rw [map_sub]; exact sub_eq_zero.2 (((Layer.mem_sub_inf_basisVectorStabilizer _).1 hg).elim (e g)).symm
  exact ⟨_, l, h, z', y, r, hy⟩
end GlobalTruth

namespace Pair
section
variable {n : ℕ} (C : Pair (D.frame n lam) 𝔫) (hp : (p : A) ∈ 𝔫)
include hp
theorem modP_tensor_X : (C.X.tensor (A ⧸ 𝔫)).ModP (D.frame n lam) p := C.goodX.tensor_modP_of_isTorsionBySet hp (torsion_quot 𝔫)
theorem modP_tensor_Y (t : Bool) : ((C.Y t).tensor (A ⧸ 𝔫)).ModP (D.frame n lam) p := (C.goodY t).tensor_modP_of_isTorsionBySet hp (torsion_quot 𝔫)
theorem restriction_injective_h0_residue_tensor : (C.X.tensor (A ⧸ 𝔫)).RestrictionInjectiveOnH0 := (C.modP_tensor_X hp).inj0 C.truthX.t0
theorem restriction_injective_h0_indexed_residue_tensor (t : Bool) : ((C.Y t).tensor (A ⧸ 𝔫)).RestrictionInjectiveOnH0 := (C.modP_tensor_Y hp t).inj0 (C.truthY t).t0
end

variable (C : Pair (D.frame T.n lam) 𝔫) (hp : (p : A) ∈ 𝔫)

def iota : Iota T lam 𝔫 ((C.X.tensor (A ⧸ 𝔫)).ρV T.dir) :=
  C.truthX.iota (C.modP_tensor_X hp) hp fun _ => C.X.C0.tensor_kills (torsion_quot 𝔫)

theorem iota_rel {B : D.Adm T.n} {h ψ} : (C.iota hp).rel B.L h ψ ↔ ∃ z, (C.X.tensor (A ⧸ 𝔫)).Infl T.dir B h z ∧
    ∀ g : D.GK, (g : 𝔾 p) ∈ B.L.U → (g : 𝔾 p) ∈ D.K1 → C.truthX.t1.j B z g = ψ g :=
  ⟨fun ⟨_, r⟩ => r, fun ⟨z, r⟩ => ⟨r.1.bot, z, r⟩⟩

include hp in
theorem acyclic (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) {k : ℕ} (E : Type) [AddCommGroup E] [Module A E]
    (hE : ∀ a ∈ 𝔫 ^ k, ∀ x : E, a • x = 0) : (C.X.tensor E).Acyclic T.dir :=
  C.goodX.acyclic hp (C.truthX.botDies (C.modP_tensor_X hp) hp (fun _ => C.X.C0.tensor_kills (torsion_quot 𝔫)) hk) E hE

end Pair
end ArtinSoluble.R
