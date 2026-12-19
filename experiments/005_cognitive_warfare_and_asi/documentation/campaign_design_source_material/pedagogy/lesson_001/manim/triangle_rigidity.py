"""
Triangle Rigidity - YouTube Long-Form Video Scenes
===================================================

3Blue1Brown-style animations explaining why triangles are rigid.

Run: manim -pql triangle_rigidity.py [SceneName]
"""

import numpy as np
from manim import *

# =============================================================================
# CONFIGURATION
# =============================================================================


class Config:
    """Shared configuration for animations."""
    PRIMARY = "#3B82F6"
    SECONDARY = "#10B981"
    ACCENT = "#F59E0B"
    DANGER = "#EF4444"
    MUTED = "#6B7280"
    NODE_COLOR = "#FBBF24"
    EDGE_COLOR = "#60A5FA"
    FILL_COLOR = "#3B82F680"


# =============================================================================
# SCENE 1: HOOK - Square vs Triangle
# =============================================================================


class SquareVsTriangle(Scene):
    """
    Hook scene: Square wiggles, triangle doesn't.
    Duration: ~30 seconds
    """

    def construct(self):
        # Title
        title = Text("The Shape That Doesn't Bend", font_size=48)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP).scale(0.7))

        # Create square on left
        square_label = Text("SQUARE", font_size=28)
        square_label.shift(LEFT * 3 + UP * 2)

        sq_pts = [LEFT * 4.5 + DOWN, LEFT * 2.5 + DOWN, LEFT * 2.5 + UP, LEFT * 4.5 + UP]
        square = Polygon(*sq_pts, stroke_color=Config.DANGER, stroke_width=4)
        sq_nodes = VGroup(*[Dot(p, color=Config.NODE_COLOR, radius=0.12) for p in sq_pts])

        self.play(Write(square_label), Create(square), FadeIn(sq_nodes))

        # Create triangle on right
        tri_label = Text("TRIANGLE", font_size=28)
        tri_label.shift(RIGHT * 3 + UP * 2)

        tri_pts = [RIGHT * 1.5 + DOWN, RIGHT * 4.5 + DOWN, RIGHT * 3 + UP]
        triangle = Polygon(*tri_pts, stroke_color=Config.SECONDARY, stroke_width=4)
        tri_nodes = VGroup(*[Dot(p, color=Config.NODE_COLOR, radius=0.12) for p in tri_pts])

        self.play(Write(tri_label), Create(triangle), FadeIn(tri_nodes))
        self.wait(0.5)

        # Animate square shearing
        shear_label = Text("SHEARS", font_size=24, color=Config.DANGER)
        shear_label.next_to(square, DOWN)

        # Shear the square
        sheared_pts = [
            LEFT * 4.5 + DOWN,
            LEFT * 2.5 + DOWN,
            LEFT * 2 + UP,  # shifted right
            LEFT * 4 + UP,  # shifted right
        ]
        sheared_square = Polygon(*sheared_pts, stroke_color=Config.DANGER, stroke_width=4)

        self.play(Write(shear_label))
        self.play(
            Transform(square, sheared_square),
            sq_nodes[2].animate.move_to(LEFT * 2 + UP),
            sq_nodes[3].animate.move_to(LEFT * 4 + UP),
            run_time=1,
        )

        # Shake back
        original_square = Polygon(*sq_pts, stroke_color=Config.DANGER, stroke_width=4)
        self.play(
            Transform(square, original_square),
            sq_nodes[2].animate.move_to(LEFT * 2.5 + UP),
            sq_nodes[3].animate.move_to(LEFT * 4.5 + UP),
            run_time=0.5,
        )

        # Shear again
        self.play(
            Transform(square, sheared_square),
            sq_nodes[2].animate.move_to(LEFT * 2 + UP),
            sq_nodes[3].animate.move_to(LEFT * 4 + UP),
            run_time=0.5,
        )
        self.play(
            Transform(square, original_square),
            sq_nodes[2].animate.move_to(LEFT * 2.5 + UP),
            sq_nodes[3].animate.move_to(LEFT * 4.5 + UP),
            run_time=0.5,
        )

        # Triangle stays locked
        locked_label = Text("LOCKED", font_size=24, color=Config.SECONDARY)
        locked_label.next_to(triangle, DOWN)
        self.play(Write(locked_label))

        # Try to move triangle - it resists
        triangle.save_state()
        self.play(triangle.animate.shift(RIGHT * 0.1), run_time=0.2)
        self.play(triangle.animate.restore(), run_time=0.2)
        self.play(triangle.animate.shift(LEFT * 0.1), run_time=0.2)
        self.play(triangle.animate.restore(), run_time=0.2)

        # Show DOF formula
        dof_formula = Text("DOF = N - 3", font_size=40)
        dof_formula.to_edge(DOWN).shift(UP * 0.5)

        square_dof = Text("4 - 3 = 1", font_size=32, color=Config.DANGER)
        square_dof.next_to(shear_label, DOWN)

        triangle_dof = Text("3 - 3 = 0", font_size=32, color=Config.SECONDARY)
        triangle_dof.next_to(locked_label, DOWN)

        self.play(Write(dof_formula))
        self.play(Write(square_dof), Write(triangle_dof))
        self.wait(1)

        # Final message
        final = Text("Why bridges use triangles. Why spacetime is made of them.",
                     font_size=28, color=Config.ACCENT)
        final.to_edge(DOWN)
        self.play(FadeOut(dof_formula), Write(final))
        self.wait(2)


# =============================================================================
# SCENE 3: Degrees of Freedom Explanation
# =============================================================================


class DOFExplanation(Scene):
    """
    Explains degrees of freedom concept.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Degrees of Freedom", font_size=48)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Definition
        definition = Text(
            "How many ways can a shape deform internally?",
            font_size=28,
            color=Config.ACCENT
        )
        definition.next_to(title, DOWN, buff=0.5)
        self.play(Write(definition))
        self.wait(1)

        # Point in 2D
        point_title = Text("A single point in 2D:", font_size=24)
        point_title.shift(LEFT * 3 + UP * 0.5)

        point = Dot(LEFT * 3 + DOWN * 0.5, color=Config.NODE_COLOR, radius=0.2)
        point_arrows = VGroup(
            Arrow(point.get_center(), point.get_center() + RIGHT, color=Config.PRIMARY),
            Arrow(point.get_center(), point.get_center() + UP, color=Config.SECONDARY),
        )
        point_labels = VGroup(
            Text("x", font_size=20).next_to(point_arrows[0], DOWN),
            Text("y", font_size=20).next_to(point_arrows[1], RIGHT),
        )
        point_dof = Text("2 DOF", font_size=24, color=Config.ACCENT)
        point_dof.next_to(point, DOWN, buff=0.8)

        self.play(Write(point_title), FadeIn(point))
        self.play(Create(point_arrows), Write(point_labels))
        self.play(Write(point_dof))
        self.wait(1)

        # Two points connected
        edge_title = Text("Two points connected:", font_size=24)
        edge_title.shift(RIGHT * 2 + UP * 0.5)

        p1 = Dot(RIGHT * 0.5 + DOWN * 0.5, color=Config.NODE_COLOR, radius=0.15)
        p2 = Dot(RIGHT * 3.5 + DOWN * 0.5, color=Config.NODE_COLOR, radius=0.15)
        edge = Line(p1.get_center(), p2.get_center(), color=Config.EDGE_COLOR, stroke_width=4)

        edge_info = VGroup(
            Text("4 coordinates total", font_size=20),
            Text("- 1 constraint (fixed length)", font_size=20),
            Text("- 3 rigid body motions", font_size=20),
            Text("= 0 internal DOF", font_size=24, color=Config.SECONDARY),
        ).arrange(DOWN, aligned_edge=LEFT)
        edge_info.shift(RIGHT * 2 + DOWN * 1.5)

        self.play(Write(edge_title), FadeIn(p1), FadeIn(p2), Create(edge))
        self.play(Write(edge_info), run_time=2)
        self.wait(1)

        # Clear and show general formula
        self.play(
            FadeOut(point_title), FadeOut(point), FadeOut(point_arrows),
            FadeOut(point_labels), FadeOut(point_dof),
            FadeOut(edge_title), FadeOut(p1), FadeOut(p2), FadeOut(edge),
            FadeOut(edge_info), FadeOut(definition)
        )

        # General formula
        formula_title = Text("For any polygon with N edges:", font_size=32)
        formula_title.shift(UP * 1)

        formula = Text("Internal DOF = N - 3", font_size=48)
        formula.next_to(formula_title, DOWN, buff=0.5)

        explanation = VGroup(
            Text("N = number of edges (or vertices)", font_size=24),
            Text("3 = rigid body motions (2 translations + 1 rotation)", font_size=24),
        ).arrange(DOWN).next_to(formula, DOWN, buff=0.5)

        self.play(Write(formula_title))
        self.play(Write(formula))
        self.play(Write(explanation))
        self.wait(2)


class PolygonDOF(Scene):
    """
    Shows DOF for different polygons.
    Duration: ~1 minute
    """

    def construct(self):
        title = Text("Internal DOF = N - 3", font_size=40)
        title.to_edge(UP)
        self.add(title)

        # Triangle
        tri = RegularPolygon(3, color=Config.SECONDARY, stroke_width=4)
        tri.scale(0.8).shift(LEFT * 4)
        tri_label = Text("3 - 3 = 0", font_size=28, color=Config.SECONDARY)
        tri_label.next_to(tri, DOWN)
        tri_name = Text("LOCKED", font_size=20, color=Config.SECONDARY)
        tri_name.next_to(tri_label, DOWN)

        # Square
        sq = RegularPolygon(4, color=Config.DANGER, stroke_width=4)
        sq.scale(0.8).shift(LEFT * 1)
        sq_label = Text("4 - 3 = 1", font_size=28, color=Config.DANGER)
        sq_label.next_to(sq, DOWN)
        sq_name = Text("1 DOF", font_size=20, color=Config.DANGER)
        sq_name.next_to(sq_label, DOWN)

        # Pentagon
        pent = RegularPolygon(5, color=Config.ACCENT, stroke_width=4)
        pent.scale(0.8).shift(RIGHT * 2)
        pent_label = Text("5 - 3 = 2", font_size=28, color=Config.ACCENT)
        pent_label.next_to(pent, DOWN)
        pent_name = Text("2 DOF", font_size=20, color=Config.ACCENT)
        pent_name.next_to(pent_label, DOWN)

        # Hexagon
        hex_poly = RegularPolygon(6, color=Config.PRIMARY, stroke_width=4)
        hex_poly.scale(0.8).shift(RIGHT * 5)
        hex_label = Text("6 - 3 = 3", font_size=28, color=Config.PRIMARY)
        hex_label.next_to(hex_poly, DOWN)
        hex_name = Text("3 DOF", font_size=20, color=Config.PRIMARY)
        hex_name.next_to(hex_label, DOWN)

        # Animate in sequence
        self.play(Create(tri), Write(tri_label), Write(tri_name))
        self.wait(0.3)
        self.play(Create(sq), Write(sq_label), Write(sq_name))
        self.wait(0.3)
        self.play(Create(pent), Write(pent_label), Write(pent_name))
        self.wait(0.3)
        self.play(Create(hex_poly), Write(hex_label), Write(hex_name))
        self.wait(1)

        # Highlight triangle
        highlight = SurroundingRectangle(VGroup(tri, tri_label, tri_name), color=Config.SECONDARY)
        special = Text("The ONLY polygon with zero internal DOF", font_size=28, color=Config.SECONDARY)
        special.to_edge(DOWN)

        self.play(Create(highlight), Write(special))
        self.wait(2)


# =============================================================================
# SCENE 4: Three Edges Lock All
# =============================================================================


class ThreeEdgesLockAll(Scene):
    """
    Shows that three edge lengths determine everything.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Three Numbers. Complete Geometry.", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # The 3-4-5 triangle
        A = LEFT * 2 + DOWN
        B = RIGHT * 2 + DOWN
        C = LEFT * 2 + UP * 2

        triangle = Polygon(A, B, C, fill_color=Config.FILL_COLOR, fill_opacity=0.3,
                           stroke_color=Config.EDGE_COLOR, stroke_width=4)
        nodes = VGroup(
            Dot(A, color=Config.NODE_COLOR, radius=0.15),
            Dot(B, color=Config.NODE_COLOR, radius=0.15),
            Dot(C, color=Config.NODE_COLOR, radius=0.15),
        )

        # Edge labels
        edge_a = Text("a = 3", font_size=24, color=Config.PRIMARY)
        edge_a.next_to(Line(B, C).get_center(), RIGHT)
        edge_b = Text("b = 4", font_size=24, color=Config.SECONDARY)
        edge_b.next_to(Line(A, B).get_center(), DOWN)
        edge_c = Text("c = 5", font_size=24, color=Config.ACCENT)
        edge_c.next_to(Line(A, C).get_center(), LEFT)

        self.play(Create(triangle), FadeIn(nodes))
        self.play(Write(edge_a), Write(edge_b), Write(edge_c))
        self.wait(1)

        # Show derived quantities
        derived_title = Text("Everything else is COMPUTED:", font_size=28)
        derived_title.shift(RIGHT * 3 + UP * 2)

        # Angle calculation
        angle_formula = Text(
            "cos(θ) = (a² + b² - c²) / 2ab",
            font_size=24
        )
        angle_result = Text("θ = 90°", font_size=28, color=Config.SECONDARY)
        angle_group = VGroup(angle_formula, angle_result).arrange(DOWN)
        angle_group.shift(RIGHT * 3 + UP * 0.5)

        # Area calculation
        area_formula = Text(
            "Area = √(s(s-a)(s-b)(s-c))",
            font_size=24
        )
        area_result = Text("= 6", font_size=28, color=Config.SECONDARY)
        area_group = VGroup(area_formula, area_result).arrange(RIGHT)
        area_group.shift(RIGHT * 3 + DOWN * 1.5)

        self.play(Write(derived_title))
        self.play(Write(angle_group))
        self.wait(0.5)
        self.play(Write(area_group))
        self.wait(1)

        # Final message
        final = Text("Three edge lengths = ALL geometric information", font_size=28, color=Config.ACCENT)
        final.to_edge(DOWN)
        self.play(Write(final))
        self.wait(2)


# =============================================================================
# SCENE 5: Real-World Applications
# =============================================================================


class BridgeTruss(Scene):
    """
    Engineering applications of triangle rigidity.
    Duration: ~1 minute
    """

    def construct(self):
        title = Text("Engineering Discovered This First", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Square frame that collapses
        frame_title = Text("Square frame:", font_size=24)
        frame_title.shift(LEFT * 3 + UP * 1.5)

        sq_pts = [LEFT * 4 + DOWN * 0.5, LEFT * 2 + DOWN * 0.5, LEFT * 2 + UP * 1.5, LEFT * 4 + UP * 1.5]
        square_frame = VGroup(
            Line(sq_pts[0], sq_pts[1], color=Config.EDGE_COLOR, stroke_width=4),
            Line(sq_pts[1], sq_pts[2], color=Config.EDGE_COLOR, stroke_width=4),
            Line(sq_pts[2], sq_pts[3], color=Config.EDGE_COLOR, stroke_width=4),
            Line(sq_pts[3], sq_pts[0], color=Config.EDGE_COLOR, stroke_width=4),
        )
        sq_nodes = VGroup(*[Dot(p, color=Config.NODE_COLOR, radius=0.1) for p in sq_pts])

        self.play(Write(frame_title), Create(square_frame), FadeIn(sq_nodes))

        # Add force arrow
        force = Arrow(LEFT * 2 + UP * 2, LEFT * 2 + UP * 1.5, color=Config.DANGER, stroke_width=3)
        force_label = Text("Force", font_size=18, color=Config.DANGER)
        force_label.next_to(force, UP)
        self.play(GrowArrow(force), Write(force_label))

        # Collapse animation
        collapse_label = Text("COLLAPSES!", font_size=24, color=Config.DANGER)
        collapse_label.next_to(square_frame, DOWN)

        collapsed_pts = [LEFT * 4 + DOWN * 0.5, LEFT * 2 + DOWN * 0.5, LEFT * 1.5 + UP * 1, LEFT * 3.5 + UP * 1]
        self.play(
            square_frame[1].animate.put_start_and_end_on(collapsed_pts[1], collapsed_pts[2]),
            square_frame[2].animate.put_start_and_end_on(collapsed_pts[2], collapsed_pts[3]),
            square_frame[3].animate.put_start_and_end_on(collapsed_pts[3], collapsed_pts[0]),
            sq_nodes[2].animate.move_to(collapsed_pts[2]),
            sq_nodes[3].animate.move_to(collapsed_pts[3]),
            Write(collapse_label),
            run_time=1
        )
        self.wait(0.5)

        # Triangulated frame
        tri_title = Text("Triangulated:", font_size=24, color=Config.SECONDARY)
        tri_title.shift(RIGHT * 3 + UP * 1.5)

        # Create triangulated square (two triangles)
        tri_pts = [RIGHT * 2 + DOWN * 0.5, RIGHT * 4 + DOWN * 0.5, RIGHT * 4 + UP * 1.5, RIGHT * 2 + UP * 1.5]
        tri_frame = VGroup(
            Line(tri_pts[0], tri_pts[1], color=Config.EDGE_COLOR, stroke_width=4),
            Line(tri_pts[1], tri_pts[2], color=Config.EDGE_COLOR, stroke_width=4),
            Line(tri_pts[2], tri_pts[3], color=Config.EDGE_COLOR, stroke_width=4),
            Line(tri_pts[3], tri_pts[0], color=Config.EDGE_COLOR, stroke_width=4),
            Line(tri_pts[0], tri_pts[2], color=Config.SECONDARY, stroke_width=4),  # Diagonal!
        )
        tri_nodes = VGroup(*[Dot(p, color=Config.NODE_COLOR, radius=0.1) for p in tri_pts])

        self.play(Write(tri_title), Create(tri_frame), FadeIn(tri_nodes))

        # Add force
        force2 = Arrow(RIGHT * 4 + UP * 2, RIGHT * 4 + UP * 1.5, color=Config.DANGER, stroke_width=3)
        self.play(GrowArrow(force2))

        # Stays rigid
        rigid_label = Text("RIGID!", font_size=24, color=Config.SECONDARY)
        rigid_label.next_to(tri_frame, DOWN)
        self.play(Write(rigid_label))

        # Try to move - stays in place
        tri_frame.save_state()
        self.play(tri_frame.animate.shift(RIGHT * 0.05), run_time=0.2)
        self.play(tri_frame.animate.restore(), run_time=0.2)

        # Applications list
        apps = VGroup(
            Text("Bridges", font_size=22),
            Text("Cranes", font_size=22),
            Text("Geodesic domes", font_size=22),
            Text("Every roof truss", font_size=22),
        ).arrange(DOWN, aligned_edge=LEFT)
        apps.to_edge(DOWN).shift(UP * 0.5)
        apps_title = Text("All triangles:", font_size=24, color=Config.ACCENT)
        apps_title.next_to(apps, LEFT, buff=0.5)

        self.play(Write(apps_title), Write(apps), run_time=1.5)
        self.wait(2)


class SpacetimeTriangulation(Scene):
    """
    Physics uses triangle rigidity too.
    Duration: ~1 minute
    """

    def construct(self):
        title = Text("Physics Uses This Too", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Curved surface
        subtitle = Text("Einstein's curved spacetime is impossible to compute exactly.", font_size=24)
        subtitle.next_to(title, DOWN)
        self.play(Write(subtitle))

        # Show curved surface (using wavy lines to suggest curvature)
        surface = VGroup()
        for i in range(-4, 5):
            wave = ParametricFunction(
                lambda t, offset=i: np.array([t, offset * 0.5 + 0.3 * np.sin(t * 2), 0]),
                t_range=[-2.5, 2.5],
                color=BLUE_C,
                stroke_width=1.5,
            )
            surface.add(wave)

        self.play(Create(surface), run_time=2)
        self.wait(0.5)

        # Solution
        solution = Text("Solution: Discretize into triangles", font_size=28, color=Config.SECONDARY)
        solution.next_to(subtitle, DOWN)
        self.play(Write(solution))

        # Add triangulation overlay (simplified)
        tri_lines = VGroup()
        for i in range(-2, 3):
            for j in range(-2, 3):
                start = np.array([i * 0.5, j * 0.5, 0])
                if i < 2:
                    end = np.array([(i + 1) * 0.5, j * 0.5, 0])
                    tri_lines.add(Line(start, end, color=Config.EDGE_COLOR, stroke_width=1))
                if j < 2:
                    end = np.array([i * 0.5, (j + 1) * 0.5, 0])
                    tri_lines.add(Line(start, end, color=Config.EDGE_COLOR, stroke_width=1))
                if i < 2 and j < 2:
                    end = np.array([(i + 1) * 0.5, (j + 1) * 0.5, 0])
                    tri_lines.add(Line(start, end, color=Config.SECONDARY, stroke_width=1))

        tri_lines.scale(1.2)
        self.play(Create(tri_lines), run_time=1.5)

        # Regge calculus label
        regge = VGroup(
            Text("REGGE CALCULUS", font_size=28, color=Config.ACCENT),
            Text("Edge lengths encode the gravitational field", font_size=22),
        ).arrange(DOWN)
        regge.to_edge(DOWN)

        self.play(Write(regge))
        self.wait(2)


# =============================================================================
# SCENE 6 & 7: Wrap-up
# =============================================================================


class MinimalComplete(Scene):
    """
    The triangle as minimal complete structure.
    Duration: ~45 seconds
    """

    def construct(self):
        title = Text("The Minimal Complete Structure", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Stages
        stages = VGroup(
            Text("1 node: exists, but relative to what?", font_size=22),
            Text("2 nodes: self and other, still no structure", font_size=22),
            Text("3 nodes: CLOSURE - inside vs outside emerges", font_size=22, color=Config.SECONDARY),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3)
        stages.shift(UP * 0.5)

        for stage in stages:
            self.play(Write(stage))
            self.wait(0.5)

        # Triangle appears
        triangle = Polygon(
            DOWN + LEFT, DOWN + RIGHT, UP,
            fill_color=Config.FILL_COLOR, fill_opacity=0.5,
            stroke_color=Config.EDGE_COLOR, stroke_width=4
        )
        triangle.shift(DOWN * 1.5)

        properties = VGroup(
            Text("First closed loop", font_size=20),
            Text("Creates inside/outside", font_size=20),
            Text("Zero internal DOF", font_size=20),
            Text("All info in edge lengths", font_size=20),
        ).arrange(DOWN, aligned_edge=LEFT)
        properties.next_to(triangle, RIGHT, buff=1)

        self.play(Create(triangle))
        self.play(Write(properties), run_time=1.5)
        self.wait(2)


class Outro(Scene):
    """
    Final message and CTA.
    Duration: ~30 seconds
    """

    def construct(self):
        # Main message
        main = VGroup(
            Text("The triangle isn't IN reality.", font_size=36),
            Text("It's the SHAPE of reality.", font_size=36, color=Config.SECONDARY),
        ).arrange(DOWN)

        self.play(Write(main), run_time=2)
        self.wait(1)

        self.play(main.animate.shift(UP * 1.5))

        # Applications
        apps = Text("From bridges to black holes.", font_size=28)
        self.play(Write(apps))
        self.wait(1)

        # Next lesson tease
        tease = VGroup(
            Text("Next: The Triangle Gets a Dial", font_size=24, color=Config.ACCENT),
            Text("And that dial runs quantum mechanics.", font_size=20),
        ).arrange(DOWN)
        tease.shift(DOWN * 1.5)

        self.play(Write(tease))
        self.wait(2)

        # Subscribe CTA
        cta = Text("SUBSCRIBE for more mathematical insights", font_size=22)
        cta.to_edge(DOWN)
        self.play(Write(cta))
        self.wait(2)


# =============================================================================
# RUN INSTRUCTIONS
# =============================================================================

if __name__ == "__main__":
    print("""
    Triangle Rigidity - YouTube Video Scenes
    =========================================

    Run individual scenes:
        py -3.12 -m manim -pql triangle_rigidity.py SquareVsTriangle
        py -3.12 -m manim -pql triangle_rigidity.py DOFExplanation
        py -3.12 -m manim -pql triangle_rigidity.py PolygonDOF
        py -3.12 -m manim -pql triangle_rigidity.py ThreeEdgesLockAll
        py -3.12 -m manim -pql triangle_rigidity.py BridgeTruss
        py -3.12 -m manim -pql triangle_rigidity.py SpacetimeTriangulation
        py -3.12 -m manim -pql triangle_rigidity.py MinimalComplete
        py -3.12 -m manim -pql triangle_rigidity.py Outro

    For production quality (1080p):
        py -3.12 -m manim -pqh triangle_rigidity.py SquareVsTriangle

    Note: Set FFmpeg path first:
        export PATH="/c/Users/a343o/AppData/Local/Microsoft/WinGet/Packages/Gyan.FFmpeg_Microsoft.Winget.Source_8wekyb3d8bbwe/ffmpeg-8.0.1-full_build/bin:$PATH"
    """)
