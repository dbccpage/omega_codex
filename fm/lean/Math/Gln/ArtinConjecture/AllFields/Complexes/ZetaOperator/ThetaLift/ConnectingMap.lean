import Gln.ArtinConjecture.AllFields.Chains.Cuts.PiecesAndFaces
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Ch Function
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
variable {R G Γ Γ' I V A : Type} [CommRing R] [Group G] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] {P : Subgroup G}
  (𝔉 : Fib G I) (𝔎 : Fib P I) (pj : V → I) (κ : G → Γ) (Φ : Sys R Γ V A) (Θ : Sys R Γ' V A) (S : Submodule R A)

def res (t : List V) (a : A) : Θ.Ch :=
  if h : ∃ γ, 𝔎.ok ((t.map pj).map (𝔉.act γ)) then Θ.of (t.map (Φ.act (κ h.choose))) (Φ.ρ (κ h.choose) a) else 0

def conn : Φ.Ch →ₗ[R] Θ.Ch := Φ.desc fun t a => (-1 : ℤ) ^ t.length • (cob (res 𝔉 𝔎 pj κ Φ Θ · a) t - d (res 𝔉 𝔎 pj κ Φ Θ t a))

structure IsFace : Prop where
  fib : 𝔉.Valid
  face : Cut.Face 𝔉 𝔎
  src : Φ.Valid
  tgt : Θ.Valid
  act : ∀ γ v, pj (Φ.act (κ γ) v) = 𝔉.act γ (pj v)
  down : ∀ γ, ∃ g, (∀ v, pj (Φ.act γ v) = 𝔉.act g (pj v)) ∧ (g ∈ P → ∃ δ, Φ.act γ = Θ.act δ ∧ Φ.ρ γ = Θ.ρ δ)
  st : ∀ γ, ∀ a ∈ S, Φ.ρ γ a ∈ S
  sub : ∀ t, Φ.sub t = if 𝔉.ok (t.map pj) then S else ⊥
  sub' : ∀ t : List V, 𝔎.ok (t.map pj) → S ≤ Θ.sub t
  null : ∀ t : List V, ¬ 𝔉.bd (t.map pj) → Φ.null t ≤ Θ.null t
  bd : ∀ (t : List V) a, 𝔎.bd (t.map pj) → a ∈ Θ.null t

namespace IsFace
variable {𝔉 𝔎 pj κ Φ Θ S} (h : IsFace 𝔉 𝔎 pj κ Φ Θ S) {t u : List V} {a : A}
include h

theorem map_act (γ) (t : List V) : (t.map (Φ.act (κ γ))).map pj = (t.map pj).map (𝔉.act γ) := by simp [h.act]

theorem mem (m : a ∈ Φ.sub t) : a ∈ S := by rw [h.sub] at m; split_ifs at m <;> simp_all

theorem res_eq (m : a ∈ S) {γ} (o : 𝔎.ok ((t.map (Φ.act γ)).map pj)) : res 𝔉 𝔎 pj κ Φ Θ t a = Θ.of (t.map (Φ.act γ)) (Φ.ρ γ a) := by
  have ex : ∃ γ, 𝔎.ok ((t.map pj).map (𝔉.act γ)) := (h.down γ).imp fun g e => by simpa [comp_def, e.1] using o
  have key (γ δ : Γ) (o : 𝔎.ok ((t.map (Φ.act γ)).map pj)) (nb : ¬ 𝔎.bd ((t.map (Φ.act δ)).map pj)) :
      Θ.of (t.map (Φ.act δ)) (Φ.ρ δ a) = Θ.of (t.map (Φ.act γ)) (Φ.ρ γ a) := by
    obtain ⟨δ, rfl⟩ := mul_right_surjective γ δ
    obtain ⟨g, e, k⟩ := h.down δ
    obtain ⟨δ', e₁, e₂⟩ := k (h.face.sep g _ o (by simpa [comp_def, h.src.act_mul, e] using nb))
    rw [← h.src.list_mul, h.src.ρ_mul, e₁, e₂, h.tgt.of_act _ (h.sub' _ o (h.st _ _ m))]
  rw [res, dif_pos ex]
  by_contra ne
  exact ne ((Sys.of_null (h.bd _ _ (not_imp_comm.1 (key _ _ o) ne))).trans
    (Sys.of_null (h.bd _ _ (not_imp_comm.1 (key _ _ (by rw [h.map_act]; exact ex.choose_spec)) (Ne.symm ne)))).symm)

theorem res_off (o : ∀ γ, ¬ 𝔎.ok ((t.map (Φ.act (κ γ))).map pj)) : res 𝔉 𝔎 pj κ Φ Θ t a = 0 :=
  dif_neg (by simpa only [h.map_act, not_exists] using o)

theorem res_act (m : a ∈ S) (γ) (t : List V) : res 𝔉 𝔎 pj κ Φ Θ (t.map (Φ.act γ)) (Φ.ρ γ a) = res 𝔉 𝔎 pj κ Φ Θ t a := by
  by_cases! o : ∃ δ, 𝔎.ok ((t.map (Φ.act δ)).map pj)
  · obtain ⟨δ, o⟩ := (mul_right_surjective γ).exists.1 o
    rw [h.res_eq m o, h.res_eq (h.st _ _ m) (γ := δ) (by rwa [h.src.list_mul]), h.src.list_mul, h.src.ρ_mul]
  · rw [h.res_off fun _ => o _, h.res_off fun _ => by rw [h.src.list_mul]; exact o _]

theorem res_lin (t) : LinOn S (res 𝔉 𝔎 pj κ Φ Θ t) := .of_comb fun r a ha b hb => by
  by_cases! o : ∃ δ, 𝔎.ok ((t.map (Φ.act δ)).map pj)
  · obtain ⟨δ, o⟩ := o
    rw [h.res_eq ha o, h.res_eq hb o, h.res_eq (add_mem (S.smul_mem r ha) hb) o, (h.src.lin _).map_add, (h.src.lin _).map_smul]
    exact (Θ.isCo_of.lin _).comb r (h.sub' _ o (h.st _ _ ha)) (h.sub' _ o (h.st _ _ hb))
  · simp [h.res_off fun _ => o _]

theorem d_res (m : a ∈ S) (ok : 𝔉.ok (t.map pj)) (bd : 𝔉.bd (t.map pj)) : d (res 𝔉 𝔎 pj κ Φ Θ t a) = cob (res 𝔉 𝔎 pj κ Φ Θ · a) t := by
  by_cases! o : ∃ δ, 𝔎.ok ((t.map (Φ.act (κ δ))).map pj)
  · obtain ⟨δ, o⟩ := o
    rw [h.res_eq m o, h.tgt.d_of (h.sub' _ o (h.st _ _ m)), cob_map]
    exact cob_congr fun u l _ => (h.res_eq m (h.face.valid.admissibleAnti₂ (List.map_subset _ (List.map_subset _ l)) o)).symm
  have z (u : List V) (l : u ⊆ t) : res 𝔉 𝔎 pj κ Φ Θ u a = 0 := dite_eq_right_iff.2 fun ex =>
    h.tgt.of_null_le (h.bd _ _ (by_contra fun nb => o ex.choose ((h.face.ok _ nb).2 (by
      rw [h.map_act]; exact ⟨h.fib.admissibleAct _ _ ok, h.fib.bd_act _ _ bd⟩)))) (List.map_subset _ l)
  rw [z t (List.Subset.refl _), cob_congr fun u l _ => z u l]; simp

theorem res_null (m : a ∈ Φ.null t) (nb : ¬ 𝔉.bd (t.map pj)) (l : u ⊆ t) : res 𝔉 𝔎 pj κ Φ Θ u a = 0 := dite_eq_right_iff.2 fun _ =>
  h.tgt.of_null_le (h.null _ (by rwa [h.map_act, Fn.bd_mv h.fib]) (h.src.null_act _ _ _ m)) (List.map_subset _ l)

theorem isCo : Φ.IsCo fun t a => (-1 : ℤ) ^ t.length • (cob (res 𝔉 𝔎 pj κ Φ Θ · a) t - d (res 𝔉 𝔎 pj κ Φ Θ t a)) := by
  suffices k : Φ.IsCo fun t a => cob (res 𝔉 𝔎 pj κ Φ Θ · a) t - d (res 𝔉 𝔎 pj κ Φ Θ t a) from (Sys.IsCo.byLength fun n => k.zsmul ((-1) ^ n) :)
  refine ⟨by simp [res], fun t => .of_comb fun r a ha b hb => ?_, fun t a m n => ?_, fun γ t a m _ => by simp only [cob_map, h.res_act (h.mem m)]⟩
  · simp only [(h.res_lin _).comb r (h.mem ha) (h.mem hb), ArtinSoluble.Z.K.cob_add, ArtinSoluble.Z.K.cob_smul, map_add, Sys.d_smul, smul_sub]; abel
  by_cases ok : 𝔉.ok (t.map pj); swap
  · obtain rfl : a = 0 := by simpa [h.sub, ok] using m
    simp [(h.res_lin _).zero]
  by_cases bd : 𝔉.bd (t.map pj)
  · rw [h.d_res (h.mem m) ok bd, sub_self]
  · rw [h.res_null n bd (List.Subset.refl _), cob_congr fun u l _ => h.res_null n bd l]; simp

theorem conn_of (m : a ∈ Φ.sub t) :
    conn 𝔉 𝔎 pj κ Φ Θ (Φ.of t a) = (-1 : ℤ) ^ t.length • (cob (res 𝔉 𝔎 pj κ Φ Θ · a) t - d (res 𝔉 𝔎 pj κ Φ Θ t a)) := h.isCo.desc_of m

omit h in
theorem _root_.ArtinAllFields.Zeta.ZetaThetaLift.cob_in {M : Type} [AddCommGroup M] {Z : AddSubgroup M} {c : List V → M} (k : ∀ u ⊆ t, u.length + 1 = t.length → c u ∈ Z) :
    cob c t ∈ Z := by
  rw [← QuotientAddGroup.ker_mk' Z] at k ⊢
  simp only [AddMonoidHom.mem_ker] at k ⊢
  rw [map_cob, cob_congr k]; simp

theorem conn_mem (m : a ∈ Φ.sub t) (Z : AddSubgroup Θ.Ch) (k : ∀ u ⊆ t, u.length + 1 = t.length → ∀ γ a, Θ.of (u.map (Φ.act (κ γ))) a ∈ Z) :
    conn 𝔉 𝔎 pj κ Φ Θ (Φ.of t a) ∈ Z := by
  rw [h.conn_of m]
  refine zsmul_mem (sub_mem (cob_in fun u l e => ?_) ?_) _ <;> unfold res <;> split_ifs with o
  · exact k u l e _ _
  · simp
  · rw [h.tgt.d_of (h.sub' _ (by rw [h.map_act]; exact o.choose_spec) (h.st _ _ (h.mem m))), cob_map]
    exact cob_in fun u l e => k u l e _ _
  · simp

theorem isHom : IsHom (-1) (conn 𝔉 𝔎 pj κ Φ Θ) := h.isCo.isHom h.src
  (fun t a m => by rw [← h.conn_of m]; exact h.conn_mem m _ fun u _ e _ _ => Sys.of_mem (by rw [List.length_map]; omega)) fun t _ a _ => by
    generalize res 𝔉 𝔎 pj κ Φ Θ = c
    trans cob (fun u => (-(-1 : ℤ) ^ t.length) • (cob (c · a) u - d (c u a))) t
    · rw [ArtinSoluble.Z.K.cob_smul, ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_cob, map_zsmul, map_sub, h.tgt.isDifferentialGraded₂.dd, map_cob]; simp
    · exact cob_congr fun u _ e => by simp [← e, pow_succ]

theorem natural {Γ₁ Γ₁' V₁ A₁ : Type} [Group Γ₁] [Group Γ₁'] [AddCommGroup A₁] [Module R A₁] {Φ₁ : Sys R Γ₁ V₁ A₁} {Θ₁ : Sys R Γ₁' V₁ A₁} {pj₁ κ₁ S₁}
    (h₁ : IsFace 𝔉 𝔎 pj₁ κ₁ Φ₁ Θ₁ S₁) {q q' π f} (m : Φ.IsMap Φ₁ q π f) (m' : Θ.IsMap Θ₁ q' π f) (e : ∀ v, pj₁ (π v) = pj v) :
    ∀ x, Θ.map Θ₁ π f (conn 𝔉 𝔎 pj κ Φ Θ x) = conn 𝔉 𝔎 pj₁ κ₁ Φ₁ Θ₁ (Φ.map Φ₁ π f x) := by
  refine Sys.Ch.ind' (by simp) (fun t ne a ha => ?_) (by simp +contextual)
  have fa := m.sub t ne a ha
  have k (u : List V) : Θ.map Θ₁ π f (res 𝔉 𝔎 pj κ Φ Θ u a) = res 𝔉 𝔎 pj₁ κ₁ Φ₁ Θ₁ (u.map π) (f a) := by
    by_cases! o : ∃ δ, 𝔎.ok ((u.map (Φ.act δ)).map pj)
    · obtain ⟨δ, o⟩ := o
      rw [h.res_eq (h.mem ha) o, h₁.res_eq (h₁.mem fa) (γ := q δ) (by simpa [comp_def, ← m.act, e] using o), m'.map_of (h.sub' _ o (h.st _ _ (h.mem ha)))]
      simp [comp_def, m.act, m.eqv δ t ne a ha]
    · rw [h.res_off fun _ => o _, h₁.res_off fun γ => by simpa [comp_def, h.act, h₁.act, e] using o (κ γ), map_zero]
  simp only [m.map_of ha, h.conn_of ha, h₁.conn_of fa, map_zsmul, map_sub, map_cob, cob_map, ← (m'.isHom h.tgt h₁.tgt).comm, k, List.length_map]

end IsFace

variable {𝔉 𝔎 S} {ρ : Representation R G A} (v : 𝔉.Valid) (F : Cut.Face 𝔉 𝔎) (st : ∀ γ, ∀ a ∈ S, ρ γ a ∈ S)
include v F st

theorem isFace_sys : IsFace 𝔉 𝔎 id id (𝔉.sys (fun γ => ρ γ) S) (𝔎.sys (fun γ => ρ.comp P.subtype γ) S) S :=
  ⟨v, F, Fn.valid_sys v st, Fn.valid_sys F.valid fun γ => st γ, fun _ _ => rfl, fun γ => ⟨γ, fun _ => rfl, fun m => ⟨⟨γ, m⟩, (F.act ⟨γ, m⟩).symm, rfl⟩⟩, st,
    by simp, by simp +contextual, by simp +contextual, by simp +contextual⟩

open Fn in
theorem co_conn {n : ℕ} {x} (hx : x ∈ DifferentialGrading.X n) (t) :
    co 𝔎 (ρ.comp P.subtype) S (conn 𝔉 𝔎 id id _ _ x) t = (-1 : ℤ) ^ (n + 1) • 𝔎.keep (del (Cut.ab 𝔉) (co 𝔉 ρ S x)) t := by
  have h := isFace_sys v F st
  have va := Cut.valid_ab v
  unfold Fib.keep; split_ifs with o; swap
  · rw [smul_zero]; exact (mixed_co F.valid (fun γ => st γ) _).cell t fun c => o c.2
  have ct : Cell 𝔎 t := ⟨fun e => o.2 (e ▸ F.nil), o⟩
  have ca : Cell (Cut.ab 𝔉) t := ⟨ct.1, ((F.ok t o.2).1 o.1).1, id⟩
  have lf x := lf_of_finite_support_mod_act v (mixed_co v st x).fin
  refine sub_eq_zero.1 (Sys.mem_of_deg (S := ⊥) (AddMonoidHom.mk' (fun x => co 𝔎 (ρ.comp P.subtype) S (conn 𝔉 𝔎 id id _ _ x) t -
    (-1 : ℤ) ^ (n + 1) • del (Cut.ab 𝔉) (co 𝔉 ρ S x) t) fun x y => ?_) (fun s a m l => sub_eq_zero.2 ?_) hx)
  · simp only [map_add, Pi.add_def, (lf x).del_add (lf y), smul_add]; abel
  by_cases z : (𝔉.sys (fun γ => ρ γ) S).of s a = 0
  · simp only [z, map_zero, Pi.zero_def, del_zero, smul_zero]
  have nb : ¬ 𝔉.bd s := fun k => z (Sys.of_null (by simp [k]))
  have e₁ : gen 𝔉 ρ s a = gen (Cut.ab 𝔉) ρ s a := funext fun u => by
    by_cases k : ∃ γ, s.map (𝔉.act γ) = u
    · obtain ⟨γ, rfl⟩ := k
      exact (gen_mv v γ).trans (.trans (by simp [Cell, Cut.ab, nb]) (gen_mv va γ).symm)
    · exact (gen_off k).trans (gen_off (𝔉 := Cut.ab 𝔉) k).symm
  have e₂ : res 𝔉 𝔎 id id (𝔉.sys (fun γ => ρ γ) S) (𝔎.sys (fun γ => ρ.comp P.subtype γ) S) s a = 0 := dite_eq_right_iff.2 fun ex =>
    Sys.of_null (h.bd _ _ (by
      rw [h.map_act]; exact by_contra fun k => nb (by simpa using (bd_mv v).1 ((F.ok _ k).1 ex.choose_spec).2)))
  rw [h.conn_of m, e₂, map_zero, sub_zero, map_zsmul, show s.length = n + 1 by omega, co_of v m, e₁, ← co_of va (S := S) m, ← co_d va st, Pi.smul_apply, map_cob]
  refine congrArg _ (.trans ?_ (congrFun ((gen_isCo va).desc_d (valid_sys va st) m) t).symm)
  refine (map_cob (Pi.evalAddMonoidHom (fun _ => A) t) _ _).trans (.trans (cob_congr fun u _ _ => ?_) (map_cob (Pi.evalAddMonoidHom (fun _ => A) t) _ _).symm)
  simp only [Pi.evalAddMonoidHom_apply]
  have e {γ} (o : 𝔎.ok ((u.map (𝔉.act γ)).map id)) := (congrArg (co 𝔎 _ S) (h.res_eq (h.mem m) o)).trans (co_of F.valid (h.sub' _ o (st γ a (h.mem m))))
  by_cases k : ∃ γ, u.map (𝔉.act γ) = t
  · obtain ⟨γ, rfl⟩ := k
    rw [e (γ := γ) (by simpa using o.1)]
    refine .trans ?_ ((gen_mv va γ).trans (if_pos ((cell_mv va).1 ca))).symm
    simpa only [mv_one F.valid, if_pos ct, map_one] using! gen_mv (ρ := ρ.comp P.subtype) (s := u.map (𝔉.act γ)) (b := ρ γ a) F.valid 1
  rw [gen_off (𝔉 := Cut.ab 𝔉) k]
  by_cases! o : ∃ γ, 𝔎.ok ((u.map (𝔉.act γ)).map id)
  · obtain ⟨γ, o⟩ := o
    rw [e o]; exact gen_off fun ⟨δ, e⟩ => k ⟨δ * γ, by rw [← mv_mv v, ← F.act]; exact e⟩
  · rw [h.res_off o, map_zero]; rfl

end ArtinAllFields.Zeta.ZetaThetaLift
